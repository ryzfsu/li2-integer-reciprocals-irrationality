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
def q11EdgeS001G022082P02U : Rat := ((595282369803031762181 : Rat) / 313219209776942845000)
def q11EdgeS001G022082P02LogArgument : Rat := ((355539727295584077899216834649522141876761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082P02AtanArgument : Rat := ((595282369803031762181 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082P02U_exact : q11EdgeS001G022082X - pinnedEdge 2 = q11EdgeS001G022082P02U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (16 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (595282369803031762181 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 2) = N3.frac (595282369803031762181) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P02U = N3.frac (595282369803031762181) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595282369803031762181 : Int) * 313219209776942845000 = (595282369803031762181 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 2) = q11EdgeS001G022082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P02LogArgument_exact : q11EdgeS001G022082P02U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P02LogArgument := by
  have hBridge1 : q11EdgeS001G022082P02U = N3.frac (595282369803031762181) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595282369803031762181 : Int) * (595282369803031762181 : Int) * (98106273373292528301859394396694025000000 : Int) = (354361099798313461191560584649522141876761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082P02U * q11EdgeS001G022082P02U) = N3.frac (354361099798313461191560584649522141876761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02U ^ 2) = (q11EdgeS001G022082P02U * q11EdgeS001G022082P02U) := pow_two q11EdgeS001G022082P02U
  have hBridge8 : (q11EdgeS001G022082P02U ^ 2) = N3.frac (354361099798313461191560584649522141876761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354361099798313461191560584649522141876761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (355539727295584077899216834649522141876761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P02U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (355539727295584077899216834649522141876761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P02LogArgument = N3.frac (355539727295584077899216834649522141876761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355539727295584077899216834649522141876761 : Int) * 98106273373292528301859394396694025000000 = (355539727295584077899216834649522141876761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P02U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P02AtanArgument_exact : q11EdgeS001G022082P02U / q11EdgeS001G022082Y = q11EdgeS001G022082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P02U = N3.frac (595282369803031762181) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595282369803031762181 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (595282369803031762181 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P02U / q11EdgeS001G022082Y) = N3.frac (595282369803031762181) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P02AtanArgument = N3.frac (595282369803031762181) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595282369803031762181 : Int) * 34331144712500000000 = (595282369803031762181 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P02U / q11EdgeS001G022082Y) = q11EdgeS001G022082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P02LogK : Int := 2
def q11EdgeS001G022082P02LogDown : Rat := ((15565074981 : Rat) / 17179869184)
def q11EdgeS001G022082P02LogUp : Rat := ((996164798785 : Rat) / 1099511627776)
def q11EdgeS001G022082P02LogY : Rat := ((-1614794203 : Rat) / 32744944165)
theorem q11EdgeS001G022082P02LogK_exact : logRed q11EdgeS001G022082P02LogArgument = q11EdgeS001G022082P02LogK := by
  have hBridge1 : q11EdgeS001G022082P02LogArgument = N3.frac (355539727295584077899216834649522141876761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7314214804147890928886929055174013604841 : Int) * 355539727295584077899216834649522141876761 + (-26506907738236416746283868921554750807711 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P02LogArgument.num = (355539727295584077899216834649522141876761 : Int) ∧ q11EdgeS001G022082P02LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (7314214804147890928886929055174013604841) (-26506907738236416746283868921554750807711) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355539727295584077899216834649522141876761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355539727295584077899216834649522141876761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355539727295584077899216834649522141876761 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (355539727295584077899216834649522141876761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (355539727295584077899216834649522141876761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P02LogArgument / pow2z (2 : Int)) = N3.frac (355539727295584077899216834649522141876761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (392425093493170113207437577586776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392425093493170113207437577586776099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (355539727295584077899216834649522141876761 : Int) * 3 ≤ (4 : Int) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503081192085928219132099806398537974369717 rfl
  have hBridge42 : (q11EdgeS001G022082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392425093493170113207437577586776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392425093493170113207437577586776099999999 rfl
  have hInt45 : (2 : Int) * 392425093493170113207437577586776100000000 ≤ (355539727295584077899216834649522141876761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281768994900412007282775348775014225630283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355539727295584077899216834649522141876761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G022082P02LogDown_exact : rdn (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK) = q11EdgeS001G022082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogArgument = N3.frac (355539727295584077899216834649522141876761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355539727295584077899216834649522141876761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (355539727295584077899216834649522141876761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK) = N3.frac (355539727295584077899216834649522141876761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392425093493170113207437577586776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996164798784 : Int) * 392425093493170113207437577586776100000000 ≤ (355539727295584077899216834649522141876761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386594286066333012107126719711240296513536 rfl
  have hInt18 : (355539727295584077899216834649522141876761 : Int) * 1099511627776 < ((996164798784 : Int)+1) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5830807426837101100310857875535803486463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK)) = N3.frac (996164798784) 1099511627776 := root129_rdn_cert (996164798784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P02LogDown = N3.frac (15565074981) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996164798784 : Int) * 17179869184 = (15565074981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK)) = q11EdgeS001G022082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P02LogUp_exact : rup (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK) = q11EdgeS001G022082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogArgument = N3.frac (355539727295584077899216834649522141876761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355539727295584077899216834649522141876761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (355539727295584077899216834649522141876761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK) = N3.frac (355539727295584077899216834649522141876761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392425093493170113207437577586776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996164798785 : Int)-1) * 392425093493170113207437577586776100000000 < (355539727295584077899216834649522141876761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386594286066333012107126719711240296513535 rfl
  have hInt18 : (355539727295584077899216834649522141876761 : Int) * 1099511627776 ≤ (996164798785 : Int) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5830807426837101100310857875535803486464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK)) = N3.frac (996164798785) 1099511627776 := root129_rup_cert (996164798785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P02LogUp = N3.frac (996164798785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996164798785 : Int) * 1099511627776 = (996164798785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P02LogArgument / pow2z q11EdgeS001G022082P02LogK)) = q11EdgeS001G022082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P02LogY_exact : logCoordinate q11EdgeS001G022082P02LogDown = q11EdgeS001G022082P02LogY := by
  have hBridge1 : q11EdgeS001G022082P02LogDown = N3.frac (15565074981) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((15565074981 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-1614794203 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P02LogDown - (1 : Rat)) = N3.frac (-1614794203) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((15565074981 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (32744944165 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P02LogDown + (1 : Rat)) = N3.frac (32744944165) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1614794203 : Int) * 17179869184 * (32744944165 : Int) = (-1614794203 : Int) * 17179869184 * (32744944165 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P02LogDown - (1 : Rat)) / (q11EdgeS001G022082P02LogDown + (1 : Rat))) = N3.frac (-1614794203) (32744944165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P02LogDown = ((q11EdgeS001G022082P02LogDown - (1 : Rat)) / (q11EdgeS001G022082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P02LogDown = N3.frac (-1614794203) (32744944165) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt23 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1614794203 : Int) * 32744944165 = (-1614794203 : Int) * 32744944165 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P02LogDown = q11EdgeS001G022082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P02LogH0 : Rat := ((89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492 : Rat) / 89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375)
def q11EdgeS001G022082P02LogH1 : Rat := ((27797623256627617351872104320503058937521814271010032380634059132113721849439189486613 : Rat) / 83271153996728714619527810329349590237236033773519980246085661062584568291179524609375)
def q11EdgeS001G022082P02LogH2 : Rat := ((15559342617689230198111116196850910898948672048141157881241475232 : Rat) / 77661553703094164314743812483694697169950605337060197273081984375)
def q11EdgeS001G022082P02LogH3 : Rat := ((10366731263455947313767955799915707344090973 : Rat) / 72429846760806480537068594785829654127639375)
def q11EdgeS001G022082P02LogH4 : Rat := ((1074364826811002242396 : Rat) / 9650082315320707925025)
def q11EdgeS001G022082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P02LogP1 : Rat := ((2607560318042405209 : Rat) / 1072231368368967547225)
def q11EdgeS001G022082P02LogP2 : Rat := ((6799370812229409404531591125750333681 : Rat) / 1149680107314388579953469758505232605200625)
def q11EdgeS001G022082P02LogP3 : Rat := ((17729769517625165816193674258653245750624458739562544329 : Rat) / 1232723074652288322456250991804677732856358814873971385287015625)
def q11EdgeS001G022082P02LogP4 : Rat := ((46231443442197218562393431139577620082646573274095179324779362882843009761 : Rat) / 1321764349154424041579806513164279210114857678944761591207708905755310607796500390625)
def q11EdgeS001G022082P02LogP5 : Rat := ((120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049 : Rat) / 1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625)
def q11EdgeS001G022082P02LogP6 : Rat := ((314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241 : Rat) / 1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625)
theorem q11EdgeS001G022082P02LogH6_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 6 0 = q11EdgeS001G022082P02LogH6 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P02LogH5_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 5 1 = q11EdgeS001G022082P02LogH5 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607560318042405209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1072231368368967547225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH6)) = q11EdgeS001G022082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 5 0 q11EdgeS001G022082P02LogH6 q11EdgeS001G022082P02LogH5 q11EdgeS001G022082P02LogH6_exact hBridge32
theorem q11EdgeS001G022082P02LogH4_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 4 2 = q11EdgeS001G022082P02LogH4 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH4 = N3.frac (1074364826811002242396) (9650082315320707925025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607560318042405209 : Int) * (1 : Int) * (1072231368368967547225 : Int) = (237050938003855019 : Int) * 1072231368368967547225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH5) = N3.frac (237050938003855019) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9650082315320707925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1072231368368967547225 + (237050938003855019 : Int) * 9) * (9650082315320707925025 : Int) = (1074364826811002242396 : Int) * 9 * 1072231368368967547225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH5)) = N3.frac (1074364826811002242396) (9650082315320707925025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9650082315320707925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9650082315320707925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1074364826811002242396 : Int) * 9650082315320707925025 = (1074364826811002242396 : Int) * 9650082315320707925025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH5)) = q11EdgeS001G022082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 4 1 q11EdgeS001G022082P02LogH5 q11EdgeS001G022082P02LogH4 q11EdgeS001G022082P02LogH5_exact hBridge32
theorem q11EdgeS001G022082P02LogH3_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 3 3 = q11EdgeS001G022082P02LogH3 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH3 = N3.frac (10366731263455947313767955799915707344090973) (72429846760806480537068594785829654127639375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P02LogH4 = N3.frac (1074364826811002242396) (9650082315320707925025) := rfl
  have hInt19 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9650082315320707925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10347120965829497219581227826547093446805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607560318042405209 : Int) * (1074364826811002242396 : Int) * (10347120965829497219581227826547093446805625 : Int) = (2801471089492870598103996195516271040764 : Int) * 1072231368368967547225 * 9650082315320707925025 := rfl
  have hBridge23 : ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH4) = N3.frac (2801471089492870598103996195516271040764) (10347120965829497219581227826547093446805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10347120965829497219581227826547093446805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72429846760806480537068594785829654127639375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10347120965829497219581227826547093446805625 + (2801471089492870598103996195516271040764 : Int) * 7) * (72429846760806480537068594785829654127639375 : Int) = (10366731263455947313767955799915707344090973 : Int) * 7 * 10347120965829497219581227826547093446805625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH4)) = N3.frac (10366731263455947313767955799915707344090973) (72429846760806480537068594785829654127639375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72429846760806480537068594785829654127639375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72429846760806480537068594785829654127639375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10366731263455947313767955799915707344090973 : Int) * 72429846760806480537068594785829654127639375 = (10366731263455947313767955799915707344090973 : Int) * 72429846760806480537068594785829654127639375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH4)) = q11EdgeS001G022082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 3 2 q11EdgeS001G022082P02LogH4 q11EdgeS001G022082P02LogH3 q11EdgeS001G022082P02LogH4_exact hBridge32
theorem q11EdgeS001G022082P02LogH2_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 2 4 = q11EdgeS001G022082P02LogH2 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH2 = N3.frac (15559342617689230198111116196850910898948672048141157881241475232) (77661553703094164314743812483694697169950605337060197273081984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P02LogH3 = N3.frac (10366731263455947313767955799915707344090973) (72429846760806480537068594785829654127639375) := rfl
  have hInt19 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72429846760806480537068594785829654127639375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77661553703094164314743812483694697169950605337060197273081984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607560318042405209 : Int) * (10366731263455947313767955799915707344090973 : Int) * (77661553703094164314743812483694697169950605337060197273081984375 : Int) = (27031877070397335162353700111971464958550980729118426625078357 : Int) * 1072231368368967547225 * 72429846760806480537068594785829654127639375 := rfl
  have hBridge23 : ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH3) = N3.frac (27031877070397335162353700111971464958550980729118426625078357) (77661553703094164314743812483694697169950605337060197273081984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77661553703094164314743812483694697169950605337060197273081984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77661553703094164314743812483694697169950605337060197273081984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77661553703094164314743812483694697169950605337060197273081984375 + (27031877070397335162353700111971464958550980729118426625078357 : Int) * 5) * (77661553703094164314743812483694697169950605337060197273081984375 : Int) = (15559342617689230198111116196850910898948672048141157881241475232 : Int) * 5 * 77661553703094164314743812483694697169950605337060197273081984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH3)) = N3.frac (15559342617689230198111116196850910898948672048141157881241475232) (77661553703094164314743812483694697169950605337060197273081984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77661553703094164314743812483694697169950605337060197273081984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77661553703094164314743812483694697169950605337060197273081984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15559342617689230198111116196850910898948672048141157881241475232 : Int) * 77661553703094164314743812483694697169950605337060197273081984375 = (15559342617689230198111116196850910898948672048141157881241475232 : Int) * 77661553703094164314743812483694697169950605337060197273081984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH3)) = q11EdgeS001G022082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 2 3 q11EdgeS001G022082P02LogH3 q11EdgeS001G022082P02LogH2 q11EdgeS001G022082P02LogH3_exact hBridge32
theorem q11EdgeS001G022082P02LogH1_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 1 5 = q11EdgeS001G022082P02LogH1 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH1 = N3.frac (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613) (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P02LogH2 = N3.frac (15559342617689230198111116196850910898948672048141157881241475232) (77661553703094164314743812483694697169950605337060197273081984375) := rfl
  have hInt19 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77661553703094164314743812483694697169950605337060197273081984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607560318042405209 : Int) * (15559342617689230198111116196850910898948672048141157881241475232 : Int) * (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) = (40571924384712478696167544053195525109803013170038965272172111252199085712681283488 : Int) * 1072231368368967547225 * 77661553703094164314743812483694697169950605337060197273081984375 := rfl
  have hBridge23 : ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH2) = N3.frac (40571924384712478696167544053195525109803013170038965272172111252199085712681283488) (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 + (40571924384712478696167544053195525109803013170038965272172111252199085712681283488 : Int) * 3) * (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) = (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613 : Int) * 3 * 83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH2)) = N3.frac (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613) (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613 : Int) * 83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 = (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613 : Int) * 83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH2)) = q11EdgeS001G022082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 1 4 q11EdgeS001G022082P02LogH2 q11EdgeS001G022082P02LogH1 q11EdgeS001G022082P02LogH2_exact hBridge32
theorem q11EdgeS001G022082P02LogH0_exact : hsum (q11EdgeS001G022082P02LogY ^ 2) 0 6 = q11EdgeS001G022082P02LogH0 := by
  have hBridge1 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt2 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge6 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge8 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P02LogH0 = N3.frac (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492) (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P02LogH1 = N3.frac (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613) (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375) := rfl
  have hInt19 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2607560318042405209 : Int) * (27797623256627617351872104320503058937521814271010032380634059132113721849439189486613 : Int) * (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) = (72483979339874869533530496986278293408077859351836788691857807336362815387902842046168186385904426967117 : Int) * 1072231368368967547225 * 83271153996728714619527810329349590237236033773519980246085661062584568291179524609375 := rfl
  have hBridge23 : ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH1) = N3.frac (72483979339874869533530496986278293408077859351836788691857807336362815387902842046168186385904426967117) (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 + (72483979339874869533530496986278293408077859351836788691857807336362815387902842046168186385904426967117 : Int) * 1) * (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) = (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492 : Int) * 1 * 89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH1)) = N3.frac (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492) (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492 : Int) * 89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 = (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492 : Int) * 89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P02LogY ^ 2) * q11EdgeS001G022082P02LogH1)) = q11EdgeS001G022082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 0 5 q11EdgeS001G022082P02LogH1 q11EdgeS001G022082P02LogH0 q11EdgeS001G022082P02LogH1_exact hBridge32
theorem q11EdgeS001G022082P02LogP0_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P02LogP0 := by
  have hBridge1 : q11EdgeS001G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P02LogP1_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P02LogP1 := by
  have hBridge1 : q11EdgeS001G022082P02LogP1 = N3.frac (2607560318042405209) (1072231368368967547225) := rfl
  have hBridge2 : q11EdgeS001G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt4 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge8 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge10 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2607560318042405209 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 1 * 1072231368368967547225 := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogP0 * (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2607560318042405209 : Int) * 1072231368368967547225 = (2607560318042405209 : Int) * 1072231368368967547225 := rfl
  have hBridge19 : (q11EdgeS001G022082P02LogP0 * (q11EdgeS001G022082P02LogY ^ 2)) = q11EdgeS001G022082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 0 q11EdgeS001G022082P02LogP0 q11EdgeS001G022082P02LogP1 q11EdgeS001G022082P02LogP0_exact hBridge19
theorem q11EdgeS001G022082P02LogP2_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P02LogP2 := by
  have hBridge1 : q11EdgeS001G022082P02LogP2 = N3.frac (6799370812229409404531591125750333681) (1149680107314388579953469758505232605200625) := rfl
  have hBridge2 : q11EdgeS001G022082P02LogP1 = N3.frac (2607560318042405209) (1072231368368967547225) := rfl
  have hBridge3 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt4 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge8 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge10 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge9.trans hBridge8
  have hInt11 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1149680107314388579953469758505232605200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2607560318042405209 : Int) * (2607560318042405209 : Int) * (1149680107314388579953469758505232605200625 : Int) = (6799370812229409404531591125750333681 : Int) * 1072231368368967547225 * 1072231368368967547225 := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogP1 * (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (6799370812229409404531591125750333681) (1149680107314388579953469758505232605200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1149680107314388579953469758505232605200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149680107314388579953469758505232605200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6799370812229409404531591125750333681 : Int) * 1149680107314388579953469758505232605200625 = (6799370812229409404531591125750333681 : Int) * 1149680107314388579953469758505232605200625 := rfl
  have hBridge19 : (q11EdgeS001G022082P02LogP1 * (q11EdgeS001G022082P02LogY ^ 2)) = q11EdgeS001G022082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 1 q11EdgeS001G022082P02LogP1 q11EdgeS001G022082P02LogP2 q11EdgeS001G022082P02LogP1_exact hBridge19
theorem q11EdgeS001G022082P02LogP3_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P02LogP3 := by
  have hBridge1 : q11EdgeS001G022082P02LogP3 = N3.frac (17729769517625165816193674258653245750624458739562544329) (1232723074652288322456250991804677732856358814873971385287015625) := rfl
  have hBridge2 : q11EdgeS001G022082P02LogP2 = N3.frac (6799370812229409404531591125750333681) (1149680107314388579953469758505232605200625) := rfl
  have hBridge3 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt4 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge8 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge10 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge9.trans hBridge8
  have hInt11 : (1149680107314388579953469758505232605200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1232723074652288322456250991804677732856358814873971385287015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6799370812229409404531591125750333681 : Int) * (2607560318042405209 : Int) * (1232723074652288322456250991804677732856358814873971385287015625 : Int) = (17729769517625165816193674258653245750624458739562544329 : Int) * 1149680107314388579953469758505232605200625 * 1072231368368967547225 := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogP2 * (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (17729769517625165816193674258653245750624458739562544329) (1232723074652288322456250991804677732856358814873971385287015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1232723074652288322456250991804677732856358814873971385287015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1232723074652288322456250991804677732856358814873971385287015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17729769517625165816193674258653245750624458739562544329 : Int) * 1232723074652288322456250991804677732856358814873971385287015625 = (17729769517625165816193674258653245750624458739562544329 : Int) * 1232723074652288322456250991804677732856358814873971385287015625 := rfl
  have hBridge19 : (q11EdgeS001G022082P02LogP2 * (q11EdgeS001G022082P02LogY ^ 2)) = q11EdgeS001G022082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 2 q11EdgeS001G022082P02LogP2 q11EdgeS001G022082P02LogP3 q11EdgeS001G022082P02LogP2_exact hBridge19
theorem q11EdgeS001G022082P02LogP4_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P02LogP4 := by
  have hBridge1 : q11EdgeS001G022082P02LogP4 = N3.frac (46231443442197218562393431139577620082646573274095179324779362882843009761) (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625) := rfl
  have hBridge2 : q11EdgeS001G022082P02LogP3 = N3.frac (17729769517625165816193674258653245750624458739562544329) (1232723074652288322456250991804677732856358814873971385287015625) := rfl
  have hBridge3 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt4 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge8 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge10 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge9.trans hBridge8
  have hInt11 : (1232723074652288322456250991804677732856358814873971385287015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17729769517625165816193674258653245750624458739562544329 : Int) * (2607560318042405209 : Int) * (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 : Int) = (46231443442197218562393431139577620082646573274095179324779362882843009761 : Int) * 1232723074652288322456250991804677732856358814873971385287015625 * 1072231368368967547225 := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogP3 * (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (46231443442197218562393431139577620082646573274095179324779362882843009761) (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46231443442197218562393431139577620082646573274095179324779362882843009761 : Int) * 1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 = (46231443442197218562393431139577620082646573274095179324779362882843009761 : Int) * 1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 := rfl
  have hBridge19 : (q11EdgeS001G022082P02LogP3 * (q11EdgeS001G022082P02LogY ^ 2)) = q11EdgeS001G022082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 3 q11EdgeS001G022082P02LogP3 q11EdgeS001G022082P02LogP4 q11EdgeS001G022082P02LogP3_exact hBridge19
theorem q11EdgeS001G022082P02LogP5_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P02LogP5 := by
  have hBridge1 : q11EdgeS001G022082P02LogP5 = N3.frac (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049) (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625) := rfl
  have hBridge2 : q11EdgeS001G022082P02LogP4 = N3.frac (46231443442197218562393431139577620082646573274095179324779362882843009761) (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625) := rfl
  have hBridge3 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt4 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge8 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge10 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge9.trans hBridge8
  have hInt11 : (1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46231443442197218562393431139577620082646573274095179324779362882843009761 : Int) * (2607560318042405209 : Int) * (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 : Int) = (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049 : Int) * 1321764349154424041579806513164279210114857678944761591207708905755310607796500390625 * 1072231368368967547225 := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogP4 * (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049) (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049 : Int) * 1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 = (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049 : Int) * 1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 := rfl
  have hBridge19 : (q11EdgeS001G022082P02LogP4 * (q11EdgeS001G022082P02LogY ^ 2)) = q11EdgeS001G022082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 4 q11EdgeS001G022082P02LogP4 q11EdgeS001G022082P02LogP5 q11EdgeS001G022082P02LogP4_exact hBridge19
theorem q11EdgeS001G022082P02LogP6_exact : (q11EdgeS001G022082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P02LogP6 := by
  have hBridge1 : q11EdgeS001G022082P02LogP6 = N3.frac (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241) (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625) := rfl
  have hBridge2 : q11EdgeS001G022082P02LogP5 = N3.frac (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049) (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625) := rfl
  have hBridge3 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hInt4 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge8 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge10 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge9.trans hBridge8
  have hInt11 : (1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120551277365695247874808170615785094396089982039537152175210521123783263038404064341104245049 : Int) * (2607560318042405209 : Int) * (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 : Int) = (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241 : Int) * 1417237196755165883272161160164717729447717059861385965704703702734096246730878720429076836067660634765625 * 1072231368368967547225 := rfl
  have hBridge15 : (q11EdgeS001G022082P02LogP5 * (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241) (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241 : Int) * 1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 = (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241 : Int) * 1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 := rfl
  have hBridge19 : (q11EdgeS001G022082P02LogP5 * (q11EdgeS001G022082P02LogY ^ 2)) = q11EdgeS001G022082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02LogY ^ 2) 5 q11EdgeS001G022082P02LogP5 q11EdgeS001G022082P02LogP6 q11EdgeS001G022082P02LogP5_exact hBridge19
def q11EdgeS001G022082P02LogPositive : QI := ⟨((1415715427129 : Rat) / 1099511627776), ((1415715427131 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P02LogPositive_exact : logPos q11EdgeS001G022082P02LogArgument q11EdgeS001G022082P02LogK = q11EdgeS001G022082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P02LogArgument q11EdgeS001G022082P02LogK q11EdgeS001G022082P02LogDown q11EdgeS001G022082P02LogUp q11EdgeS001G022082P02LogY q11EdgeS001G022082P02LogH0 q11EdgeS001G022082P02LogP6 q11EdgeS001G022082P02LogPositive
    q11EdgeS001G022082P02LogDown_exact q11EdgeS001G022082P02LogUp_exact q11EdgeS001G022082P02LogY_exact q11EdgeS001G022082P02LogH0_exact q11EdgeS001G022082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02LogDown = N3.frac (15565074981) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G022082P02LogUp = N3.frac (996164798785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P02LogY = N3.frac (-1614794203) (32744944165) := rfl
  have hBridge7 : q11EdgeS001G022082P02LogH0 = N3.frac (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492) (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375) := rfl
  have hBridge8 : q11EdgeS001G022082P02LogP6 = N3.frac (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241) (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (15565074981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15565074980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (32744944165 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32744944164 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1614794203 : Int) * 1 < (0 : Int) * 32744944165 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1614794202 rfl
  have hBridge16 : q11EdgeS001G022082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082P02LogY) = N3.frac (1614794203) (32744944165) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1614794203) (32744944165))
  have hInt18 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1614794203 : Int) * (89358427374915325515679683587363495248614252630619152628088191079584426359433262229078008858648524417201492 : Int) * (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) = (-144295470514209775258577538661748816181280338931101307964609025928069243334293226212894026739728283643400922764550876 : Int) * 32744944165 * 89285943395575450646146153090377216955206174771267315839396333272248063544045359387031840672262619990234375 := rfl
  have hBridge22 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0) = N3.frac (-144295470514209775258577538661748816181280338931101307964609025928069243334293226212894026739728283643400922764550876) (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-144295470514209775258577538661748816181280338931101307964609025928069243334293226212894026739728283643400922764550876 : Int) * (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) = (-288590941028419550517155077323497632362560677862202615929218051856138486668586452425788053479456567286801845529101752 : Int) * 1 * 2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) = N3.frac (-288590941028419550517155077323497632362560677862202615929218051856138486668586452425788053479456567286801845529101752) (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49759419476946368927429825514421129118960963166916902860435991007779612208744266330972375860599478554725874004273100575943142227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1614794203 : Int) * (314344727148110504951432893976332882872998437150580709569999157379732609498751492365627745065954338384090060241 : Int) * (49759419476946368927429825514421129118960963166916902860435991007779612208744266330972375860599478554725874004273100575943142227783203125 : Int) = (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * 32744944165 * 1519606178780191208410625961878812356770465825190907081836399613472347852719090636781129349059602482749442611678159218994140625 := rfl
  have hBridge32 : ((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) = N3.frac (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923) (49759419476946368927429825514421129118960963166916902860435991007779612208744266330972375860599478554725874004273100575943142227783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (32744944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1614794203 : Int) * (-1614794203 : Int) * (1072231368368967547225 : Int) = (2607560318042405209 : Int) * 32744944165 * 32744944165 := rfl
  have hBridge37 : (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) = N3.frac (2607560318042405209) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082P02LogY ^ 2) = (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogY) := pow_two q11EdgeS001G022082P02LogY
  have hBridge39 : (q11EdgeS001G022082P02LogY ^ 2) = N3.frac (2607560318042405209) (1072231368368967547225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1072231368368967547225 - (2607560318042405209 : Int) * 1) * (1072231368368967547225 : Int) = (1069623808050925142016 : Int) * 1 * 1072231368368967547225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2)) = N3.frac (1069623808050925142016) (1072231368368967547225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (49759419476946368927429825514421129118960963166916902860435991007779612208744266330972375860599478554725874004273100575943142227783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1072231368368967547225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (49638409505120714435369008727226329912980487115285083922827906310048814136379936090193323416044008141445521034473857054303846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1069623808050925142016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * 1072231368368967547225 * (49638409505120714435369008727226329912980487115285083922827906310048814136379936090193323416044008141445521034473857054303846400000000000 : Int) = (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * 49759419476946368927429825514421129118960963166916902860435991007779612208744266330972375860599478554725874004273100575943142227783203125 * (1069623808050925142016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))) = N3.frac (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923) (49638409505120714435369008727226329912980487115285083922827906310048814136379936090193323416044008141445521034473857054303846400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (49638409505120714435369008727226329912980487115285083922827906310048814136379936090193323416044008141445521034473857054303846400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * (24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 : Int) = (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * 1 * 49638409505120714435369008727226329912980487115285083922827906310048814136379936090193323416044008141445521034473857054303846400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2)))) = N3.frac (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923) (24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G022082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G022082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996164798785 : Int) * 17179869184 - (15565074981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS001G022082P02LogUp - q11EdgeS001G022082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996164798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15565074981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (996164798784 : Int) = (1 : Int) * 1099511627776 * (15565074981 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082P02LogUp - q11EdgeS001G022082P02LogDown) / q11EdgeS001G022082P02LogDown) = N3.frac (1) (996164798784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (104240659960753500314274918327175292817259022942098676237938603251102509686397865789405979173692417097035594172395099814038077440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-288590941028419550517155077323497632362560677862202615929218051856138486668586452425788053479456567286801845529101752 : Int) * 24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 - (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * 2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875) * (104240659960753500314274918327175292817259022942098676237938603251102509686397865789405979173692417097035594172395099814038077440000000000 : Int) = (-10289458043727271815335618859199742821155887259547479586680004015816000147844479952237705635627940480249802817680984617706270749151662011 : Int) * 2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 * 24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) = N3.frac (-10289458043727271815335618859199742821155887259547479586680004015816000147844479952237705635627940480249802817680984617706270749151662011) (104240659960753500314274918327175292817259022942098676237938603251102509686397865789405979173692417097035594172395099814038077440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (104240659960753500314274918327175292817259022942098676237938603251102509686397865789405979173692417097035594172395099814038077440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10289458043727271815335618859199742821155887259547479586680004015816000147844479952237705635627940480249802817680984617706270749151662011 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 104240659960753500314274918327175292817259022942098676237938603251102509686397865789405979173692417097035594172395099814038077440000000000) * (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 : Int) = (6553651418910217979087633375347116802352732112134271695494989725598747374786574412750162902069045783897672414957599772010751818449994006529356177 : Int) * 104240659960753500314274918327175292817259022942098676237938603251102509686397865789405979173692417097035594172395099814038077440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogK : Rat) * L2.lo)) = N3.frac (6553651418910217979087633375347116802352732112134271695494989725598747374786574412750162902069045783897672414957599772010751818449994006529356177) (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-288590941028419550517155077323497632362560677862202615929218051856138486668586452425788053479456567286801845529101752 : Int) * 24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 + (507602043142385565798976633736495958461595861538817567897261262051676887508646645609614439188464918285329016707087582923 : Int) * 2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875) * (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 : Int) = (-51447290218636337757392282315804950548760819364907142546373835448742149054249393590759252814980586797442568172878355104712652048079827289 : Int) * 2923663231207468639452768955373944167986317498948379903450453040305494584779137311355716247890415555796837454638671875 * 24819204752560357217684504363613164956490243557642541961413953155024407068189968045096661708022004070722760517236928527151923200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) = N3.frac (-51447290218636337757392282315804950548760819364907142546373835448742149054249393590759252814980586797442568172878355104712652048079827289) (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996164798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51447290218636337757392282315804950548760819364907142546373835448742149054249393590759252814980586797442568172878355104712652048079827289 : Int) * 996164798784 + (1 : Int) * 521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000) * (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 : Int) = (-51447290218113127842285875465913481465428520462739177386646510195512843497395399045312107226006996351303186347711810101050111248079827289 : Int) * 521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 * 996164798784 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogUp - q11EdgeS001G022082P02LogDown) / q11EdgeS001G022082P02LogDown)) = N3.frac (-51447290218113127842285875465913481465428520462739177386646510195512843497395399045312107226006996351303186347711810101050111248079827289) (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51447290218113127842285875465913481465428520462739177386646510195512843497395399045312107226006996351303186347711810101050111248079827289 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000) * (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 : Int) = (6553651418915327659121174639308960236371224934578314405211064922014647218577652408339884054891279032997671316641486853636255709459783398757289583 : Int) * 521203299803767501571374591635876464086295114710493381189693016255512548431989328947029895868462085485177970861975499070190387200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogUp - q11EdgeS001G022082P02LogDown) / q11EdgeS001G022082P02LogDown)) + ((q11EdgeS001G022082P02LogK : Rat) * L2.hi)) = N3.frac (6553651418915327659121174639308960236371224934578314405211064922014647218577652408339884054891279032997671316641486853636255709459783398757289583) (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415715427129 : Int) * 5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 ≤ (6553651418910217979087633375347116802352732112134271695494989725598747374786574412750162902069045783897672414957599772010751818449994006529356177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2632338473439756545011248502319767564164669236681134630617977041737391538506799257712091077348533257925096254769716807603627376536382502550372352 rfl
  have hInt115 : (6553651418910217979087633375347116802352732112134271695494989725598747374786574412750162902069045783897672414957599772010751818449994006529356177 : Int) * 1099511627776 < ((1415715427129 : Int)+1) * 5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2457537501206410462521706494124338530428056492913527295062618820132848192274346532786247749491916795641094866929262675503700623463617497449627647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogK : Rat) * L2.lo))) = N3.frac (1415715427129) 1099511627776 := root129_rdn_cert (1415715427129 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415715427131 : Int)-1) * 5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 < (6553651418915327659121174639308960236371224934578314405211064922014647218577652408339884054891279032997671316641486853636255709459783398757289583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3160615109887070953829254397206357561193889941074162710202339514379445604355307260726688331997162594621777642106700564891526376009164950138257407 rfl
  have hInt119 : (6553651418915327659121174639308960236371224934578314405211064922014647218577652408339884054891279032997671316641486853636255709459783398757289583 : Int) * 1099511627776 ≤ (1415715427131 : Int) * 5089875974646167007532954996444106094592725729594661925680595861870239730781145790498338826840450053566191121698979483107328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1929260864759096053703700599237748533398835788520499215478256347490794126425838529771650494843287458944413479592278918215801623990835049861742592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogUp - q11EdgeS001G022082P02LogDown) / q11EdgeS001G022082P02LogDown)) + ((q11EdgeS001G022082P02LogK : Rat) * L2.hi))) = N3.frac (1415715427131) 1099511627776 := root129_rup_cert (1415715427131 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082P02LogPositive.lo = N3.frac (1415715427129) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082P02LogPositive.hi = N3.frac (1415715427131) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415715427129 : Int) * 1099511627776 = (1415715427129 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogK : Rat) * L2.lo))) = q11EdgeS001G022082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415715427131 : Int) * 1099511627776 = (1415715427131 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082P02LogY * q11EdgeS001G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P02LogY) * q11EdgeS001G022082P02LogP6) / ((1 : Rat) - (q11EdgeS001G022082P02LogY ^ 2))))) + ((q11EdgeS001G022082P02LogUp - q11EdgeS001G022082P02LogDown) / q11EdgeS001G022082P02LogDown)) + ((q11EdgeS001G022082P02LogK : Rat) * L2.hi))) = q11EdgeS001G022082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082P02LogValue : QI := ⟨((1415715427129 : Rat) / 1099511627776), ((1415715427131 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P02LogValue_exact : logI q11EdgeS001G022082P02LogArgument = q11EdgeS001G022082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P02LogArgument q11EdgeS001G022082P02LogK q11EdgeS001G022082P02LogPositive q11EdgeS001G022082P02LogValue q11EdgeS001G022082P02LogK_exact q11EdgeS001G022082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02LogArgument = N3.frac (355539727295584077899216834649522141876761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (355539727295584077899216834649522141876761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355539727295584077899216834649522141876760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P02LogPositive.lo = N3.frac (1415715427129) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082P02LogPositive.hi = N3.frac (1415715427131) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082P02LogValue.lo = N3.frac (1415715427129) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082P02LogValue.hi = N3.frac (1415715427131) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1415715427129 : Int) * 1099511627776 = (1415715427129 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082P02LogPositive.lo = q11EdgeS001G022082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1415715427131 : Int) * 1099511627776 = (1415715427131 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082P02LogPositive.hi = q11EdgeS001G022082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P02AtanMagnitude : Rat := ((595282369803031762181 : Rat) / 34331144712500000000)
def q11EdgeS001G022082P02AtanReduced : Rat := ((34331144712500000000 : Rat) / 595282369803031762181)
def q11EdgeS001G022082P02AtanRatio : Rat := ((34331144712500000000 : Rat) / 595282369803031762181)
def q11EdgeS001G022082P02AtanDown : Rat := ((31705535659 : Rat) / 549755813888)
def q11EdgeS001G022082P02AtanUp : Rat := ((63411071319 : Rat) / 1099511627776)
def q11EdgeS001G022082P02AtanIndex : Nat := 0
theorem q11EdgeS001G022082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P02AtanArgument = q11EdgeS001G022082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P02AtanArgument = N3.frac (595282369803031762181) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (595282369803031762181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595282369803031762181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P02AtanMagnitude = N3.frac (595282369803031762181) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595282369803031762181 : Int) * 34331144712500000000 = (595282369803031762181 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082P02AtanArgument = q11EdgeS001G022082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P02AtanMagnitude = q11EdgeS001G022082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P02AtanMagnitude = N3.frac (595282369803031762181) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (595282369803031762181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560951225090531762180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (595282369803031762181 : Int) = (34331144712500000000 : Int) * 1 * (595282369803031762181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P02AtanMagnitude) = N3.frac (34331144712500000000) (595282369803031762181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P02AtanReduced = N3.frac (34331144712500000000) (595282369803031762181) := rfl
  have hInt14 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 595282369803031762181 = (34331144712500000000 : Int) * 595282369803031762181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P02AtanMagnitude) = q11EdgeS001G022082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P02AtanIndex_exact : atIdx q11EdgeS001G022082P02AtanReduced = q11EdgeS001G022082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P02AtanReduced = N3.frac (34331144712500000000) (595282369803031762181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595282369803031762181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595282369803031762180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 595282369803031762181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320633212103031762180 rfl
  have hBridge13 : q11EdgeS001G022082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P02AtanIndex]
theorem q11EdgeS001G022082P02AtanRatio_exact : (q11EdgeS001G022082P02AtanReduced - (q11EdgeS001G022082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P02AtanReduced * ((q11EdgeS001G022082P02AtanIndex : Rat) / 4)) = q11EdgeS001G022082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P02AtanReduced = N3.frac (34331144712500000000) (595282369803031762181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 595282369803031762181) * (595282369803031762181 : Int) = (34331144712500000000 : Int) * 595282369803031762181 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P02AtanReduced - ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (595282369803031762181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595282369803031762181 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P02AtanReduced * ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P02AtanReduced * ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (595282369803031762181 : Int) = (34331144712500000000 : Int) * 595282369803031762181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P02AtanReduced - ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P02AtanReduced * ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (595282369803031762181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P02AtanRatio = N3.frac (34331144712500000000) (595282369803031762181) := rfl
  have hInt35 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595282369803031762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 595282369803031762181 = (34331144712500000000 : Int) * 595282369803031762181 := rfl
  have hBridge38 : ((q11EdgeS001G022082P02AtanReduced - ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P02AtanReduced * ((q11EdgeS001G022082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P02AtanDown_exact : rdn q11EdgeS001G022082P02AtanRatio = q11EdgeS001G022082P02AtanDown := by
  have hBridge1 : q11EdgeS001G022082P02AtanRatio = N3.frac (34331144712500000000) (595282369803031762181) := rfl
  have hInt2 : 0 < (595282369803031762181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63411071318 : Int) * 595282369803031762181 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326193850121393775442 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((63411071318 : Int)+1) * 595282369803031762181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269088519681637986738 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P02AtanRatio) = N3.frac (63411071318) 1099511627776 := root129_rdn_cert (63411071318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63411071318 : Int) * 549755813888 = (31705535659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P02AtanRatio) = q11EdgeS001G022082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P02AtanUp_exact : rup q11EdgeS001G022082P02AtanRatio = q11EdgeS001G022082P02AtanUp := by
  have hBridge1 : q11EdgeS001G022082P02AtanRatio = N3.frac (34331144712500000000) (595282369803031762181) := rfl
  have hInt2 : 0 < (595282369803031762181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63411071319 : Int)-1) * 595282369803031762181 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326193850121393775441 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (63411071319 : Int) * 595282369803031762181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269088519681637986739 rfl
  have hBridge5 : (rup q11EdgeS001G022082P02AtanRatio) = N3.frac (63411071319) 1099511627776 := root129_rup_cert (63411071319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P02AtanUp = N3.frac (63411071319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63411071319 : Int) * 1099511627776 = (63411071319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P02AtanRatio) = q11EdgeS001G022082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P02AtanH0 : Rat := ((1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G022082P02AtanH1 : Rat := ((1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G022082P02AtanH2 : Rat := ((2726615136555519368576437488529417230389697999850019644393224606162849931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G022082P02AtanH3 : Rat := ((9019711253633112858480324712816606659827032353679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G022082P02AtanH4 : Rat := ((3315498835017413145363455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G022082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P02AtanP1 : Rat := ((1005240991424120564281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082P02AtanP2 : Rat := ((1010509450839348833862501537988033853046961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082P02AtanP3 : Rat := ((1015805522205190642047903460282478769636190720358358730512200041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082P02AtanP4 : Rat := ((1021129350235642357633582074459225599333562436633544222791308886124937724543671335521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082P02AtanP5 : Rat := ((1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082P02AtanP6 : Rat := ((1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082P02AtanH6_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 6 0 = q11EdgeS001G022082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P02AtanH5_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 5 1 = q11EdgeS001G022082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1005240991424120564281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH6)) = q11EdgeS001G022082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P02AtanDown ^ 2) 5 0 q11EdgeS001G022082P02AtanH6 q11EdgeS001G022082P02AtanH5 q11EdgeS001G022082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca4bbffd43684536 : q11EdgeS001G022082P02AtanH4 = N3.frac (3315498835017413145363455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanH4_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 4 2 = q11EdgeS001G022082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH4 = N3.frac (3315498835017413145363455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca4bbffd43684536
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1005240991424120564281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1005240991424120564281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH5) = N3.frac (-1005240991424120564281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1005240991424120564281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315498835017413145363455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH5)) = N3.frac (3315498835017413145363455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315498835017413145363455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315498835017413145363455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH5)) = q11EdgeS001G022082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P02AtanDown ^ 2) 4 1 q11EdgeS001G022082P02AtanH5 q11EdgeS001G022082P02AtanH4 q11EdgeS001G022082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06dbd9c0448640a2 : q11EdgeS001G022082P02AtanH3 = N3.frac (9019711253633112858480324712816606659827032353679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanH3_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 3 3 = q11EdgeS001G022082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH3 = N3.frac (9019711253633112858480324712816606659827032353679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06dbd9c0448640a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P02AtanH4 = N3.frac (3315498835017413145363455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca4bbffd43684536
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1005240991424120564281 : Int) * (3315498835017413145363455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3332875335978421129282169945056360613435750855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH4) = N3.frac (-3332875335978421129282169945056360613435750855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3332875335978421129282169945056360613435750855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9019711253633112858480324712816606659827032353679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH4)) = N3.frac (9019711253633112858480324712816606659827032353679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9019711253633112858480324712816606659827032353679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9019711253633112858480324712816606659827032353679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH4)) = q11EdgeS001G022082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P02AtanDown ^ 2) 3 2 q11EdgeS001G022082P02AtanH4 q11EdgeS001G022082P02AtanH3 q11EdgeS001G022082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a4836c19329b92a : q11EdgeS001G022082P02AtanH2 = N3.frac (2726615136555519368576437488529417230389697999850019644393224606162849931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanH2_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 2 4 = q11EdgeS001G022082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH2 = N3.frac (2726615136555519368576437488529417230389697999850019644393224606162849931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a4836c19329b92a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P02AtanH3 = N3.frac (9019711253633112858480324712816606659827032353679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06dbd9c0448640a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1005240991424120564281 : Int) * (9019711253633112858480324712816606659827032353679 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1295283354708778249545166586456969756188230625890686290226997292334257 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH3) = N3.frac (-1295283354708778249545166586456969756188230625890686290226997292334257) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1295283354708778249545166586456969756188230625890686290226997292334257 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2726615136555519368576437488529417230389697999850019644393224606162849931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH3)) = N3.frac (2726615136555519368576437488529417230389697999850019644393224606162849931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2726615136555519368576437488529417230389697999850019644393224606162849931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2726615136555519368576437488529417230389697999850019644393224606162849931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH3)) = q11EdgeS001G022082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P02AtanDown ^ 2) 2 3 q11EdgeS001G022082P02AtanH3 q11EdgeS001G022082P02AtanH2 q11EdgeS001G022082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_265dce1138405870 : q11EdgeS001G022082P02AtanH1 = N3.frac (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanH1_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 1 5 = q11EdgeS001G022082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH1 = N3.frac (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_265dce1138405870
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P02AtanH2 = N3.frac (2726615136555519368576437488529417230389697999850019644393224606162849931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a4836c19329b92a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1005240991424120564281 : Int) * (2726615136555519368576437488529417230389697999850019644393224606162849931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2740905303103084166880515025504525996645234234180914495924880081733717349841683523914841914611 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH2) = N3.frac (-2740905303103084166880515025504525996645234234180914495924880081733717349841683523914841914611) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2740905303103084166880515025504525996645234234180914495924880081733717349841683523914841914611 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH2)) = N3.frac (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH2)) = q11EdgeS001G022082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P02AtanDown ^ 2) 1 4 q11EdgeS001G022082P02AtanH2 q11EdgeS001G022082P02AtanH1 q11EdgeS001G022082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca7dd0e805133183 : q11EdgeS001G022082P02AtanH0 = N3.frac (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanH0_exact : hsum (-q11EdgeS001G022082P02AtanDown ^ 2) 0 6 = q11EdgeS001G022082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge8 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (-1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P02AtanH0 = N3.frac (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca7dd0e805133183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P02AtanH1 = N3.frac (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_265dce1138405870
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1005240991424120564281 : Int) * (1373969488942795992376785819029089610368379164941005441134004281209931340282211795983072440681229 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1381170451251348500642964448532256473686209579932200165896081427210959283831074690927671852194282487723761743524581349 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH1) = N3.frac (-1381170451251348500642964448532256473686209579932200165896081427210959283831074690927671852194282487723761743524581349) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1381170451251348500642964448532256473686209579932200165896081427210959283831074690927671852194282487723761743524581349 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH1)) = N3.frac (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P02AtanDown ^ 2)) * q11EdgeS001G022082P02AtanH1)) = q11EdgeS001G022082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P02AtanDown ^ 2) 0 5 q11EdgeS001G022082P02AtanH1 q11EdgeS001G022082P02AtanH0 q11EdgeS001G022082P02AtanH1_exact hBridge33
theorem q11EdgeS001G022082P02AtanP0_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7bf160e45ffdfbf6 : q11EdgeS001G022082P02AtanP1 = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanP1_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP1 = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7bf160e45ffdfbf6
  have hBridge2 : q11EdgeS001G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge10 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1005240991424120564281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02AtanP0 * (q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1005240991424120564281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1005240991424120564281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P02AtanP0 * (q11EdgeS001G022082P02AtanDown ^ 2)) = q11EdgeS001G022082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02AtanDown ^ 2) 0 q11EdgeS001G022082P02AtanP0 q11EdgeS001G022082P02AtanP1 q11EdgeS001G022082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b555322bf507f6f : q11EdgeS001G022082P02AtanP2 = N3.frac (1010509450839348833862501537988033853046961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanP2_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP2 = N3.frac (1010509450839348833862501537988033853046961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b555322bf507f6f
  have hBridge2 : q11EdgeS001G022082P02AtanP1 = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7bf160e45ffdfbf6
  have hBridge3 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge10 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1005240991424120564281 : Int) * (1005240991424120564281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1010509450839348833862501537988033853046961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02AtanP1 * (q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (1010509450839348833862501537988033853046961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1010509450839348833862501537988033853046961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1010509450839348833862501537988033853046961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P02AtanP1 * (q11EdgeS001G022082P02AtanDown ^ 2)) = q11EdgeS001G022082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02AtanDown ^ 2) 1 q11EdgeS001G022082P02AtanP1 q11EdgeS001G022082P02AtanP2 q11EdgeS001G022082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78f5717a45a5d7da : q11EdgeS001G022082P02AtanP3 = N3.frac (1015805522205190642047903460282478769636190720358358730512200041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanP3_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP3 = N3.frac (1015805522205190642047903460282478769636190720358358730512200041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78f5717a45a5d7da
  have hBridge2 : q11EdgeS001G022082P02AtanP2 = N3.frac (1010509450839348833862501537988033853046961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b555322bf507f6f
  have hBridge3 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge10 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1010509450839348833862501537988033853046961 : Int) * (1005240991424120564281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1015805522205190642047903460282478769636190720358358730512200041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02AtanP2 * (q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (1015805522205190642047903460282478769636190720358358730512200041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1015805522205190642047903460282478769636190720358358730512200041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1015805522205190642047903460282478769636190720358358730512200041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P02AtanP2 * (q11EdgeS001G022082P02AtanDown ^ 2)) = q11EdgeS001G022082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02AtanDown ^ 2) 2 q11EdgeS001G022082P02AtanP2 q11EdgeS001G022082P02AtanP3 q11EdgeS001G022082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_400d36227352d47a : q11EdgeS001G022082P02AtanP4 = N3.frac (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanP4_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP4 = N3.frac (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_400d36227352d47a
  have hBridge2 : q11EdgeS001G022082P02AtanP3 = N3.frac (1015805522205190642047903460282478769636190720358358730512200041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78f5717a45a5d7da
  have hBridge3 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge10 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1015805522205190642047903460282478769636190720358358730512200041 : Int) * (1005240991424120564281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02AtanP3 * (q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P02AtanP3 * (q11EdgeS001G022082P02AtanDown ^ 2)) = q11EdgeS001G022082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02AtanDown ^ 2) 3 q11EdgeS001G022082P02AtanP3 q11EdgeS001G022082P02AtanP4 q11EdgeS001G022082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1cad3bff8c77d880 : q11EdgeS001G022082P02AtanP5 = N3.frac (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanP5_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP5 = N3.frac (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1cad3bff8c77d880
  have hBridge2 : q11EdgeS001G022082P02AtanP4 = N3.frac (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_400d36227352d47a
  have hBridge3 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge10 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1021129350235642357633582074459225599333562436633544222791308886124937724543671335521 : Int) * (1005240991424120564281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02AtanP4 * (q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P02AtanP4 * (q11EdgeS001G022082P02AtanDown ^ 2)) = q11EdgeS001G022082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02AtanDown ^ 2) 4 q11EdgeS001G022082P02AtanP4 q11EdgeS001G022082P02AtanP5 q11EdgeS001G022082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d2dadb850699496 : q11EdgeS001G022082P02AtanP6 = N3.frac (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanP6_exact : (q11EdgeS001G022082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P02AtanP6 = N3.frac (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d2dadb850699496
  have hBridge2 : q11EdgeS001G022082P02AtanP5 = N3.frac (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1cad3bff8c77d880
  have hBridge3 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31705535659 : Int) * (31705535659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1005240991424120564281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P02AtanDown ^ 2) = (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanDown) := pow_two q11EdgeS001G022082P02AtanDown
  have hBridge10 : (q11EdgeS001G022082P02AtanDown ^ 2) = N3.frac (1005240991424120564281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1026481080403145163334989976447287767821612562477509616528024212658556053719443355296869571359571399125401 : Int) * (1005240991424120564281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P02AtanP5 * (q11EdgeS001G022082P02AtanDown ^ 2)) = N3.frac (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P02AtanP5 * (q11EdgeS001G022082P02AtanDown ^ 2)) = q11EdgeS001G022082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P02AtanDown ^ 2) 5 q11EdgeS001G022082P02AtanP5 q11EdgeS001G022082P02AtanP6 q11EdgeS001G022082P02AtanP5_exact hBridge19
def q11EdgeS001G022082P02AtanSeries : QI := ⟨((155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Rat) / (6435 * 2 ^ 507)), ((155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G022082P02AtanShifted : QI := ⟨((155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Rat) / (6435 * 2 ^ 507)), ((155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G022082P02AtanPositive : QI := ⟨((77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103 : Rat) / (122737884521484375 * 2 ^ 507)), ((77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G022082P02AtanValue : QI := ⟨((831883958987 : Rat) / 549755813888), ((207970989747 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9543ef2abc2d5569 : q11EdgeS001G022082P02AtanSeries.lo = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6effaa61d8ceb652 : q11EdgeS001G022082P02AtanSeries.hi = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanSeries_exact : atser q11EdgeS001G022082P02AtanRatio = q11EdgeS001G022082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P02AtanRatio q11EdgeS001G022082P02AtanDown q11EdgeS001G022082P02AtanUp q11EdgeS001G022082P02AtanH0 q11EdgeS001G022082P02AtanP6 q11EdgeS001G022082P02AtanSeries
    q11EdgeS001G022082P02AtanDown_exact q11EdgeS001G022082P02AtanUp_exact q11EdgeS001G022082P02AtanH0_exact q11EdgeS001G022082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02AtanDown = N3.frac (31705535659) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082P02AtanUp = N3.frac (63411071319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P02AtanH0 = N3.frac (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca7dd0e805133183
  have hBridge7 : q11EdgeS001G022082P02AtanP6 = N3.frac (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d2dadb850699496
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31705535659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31705535659 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (31705535659 : Int) * (1246874385850525752944357025924017428871239930508413150274705853619293506437200557478676283102559845013030212989395349531 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (39532820302877569303875135928261122015614593736279175135539212087662544478731808319274850026025790320242142737579639243403889425929 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanH0) = N3.frac (39532820302877569303875135928261122015614593736279175135539212087662544478731808319274850026025790320242142737579639243403889425929) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31705535659 : Int) * (1031860858942560058552074646539730075629478311263432416275980784738351185192760011133149131820965063469954652659764742000401681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) = N3.frac (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) / (13 : Rat)) = N3.frac (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((39532820302877569303875135928261122015614593736279175135539212087662544478731808319274850026025790320242142737579639243403889425929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanH0) - ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) / (13 : Rat))) = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((39532820302877569303875135928261122015614593736279175135539212087662544478731808319274850026025790320242142737579639243403889425929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (32715701258329706969171930614295232873105191469329857816974640755720596486993965321611296795914499423639845515017130222044670489269042779 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (155324803355585900487212672996949057390748615696986832171206213180401660825402705107803661116912097973122805333963998486329399298610252127814838721821397493 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanH0) + ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) / (13 : Rat))) = N3.frac (155324803355585900487212672996949057390748615696986832171206213180401660825402705107803661116912097973122805333963998486329399298610252127814838721821397493) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63411071319 : Int) * 549755813888 - (31705535659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082P02AtanUp - q11EdgeS001G022082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((155324803355585900487212672996949057390748615696986832171206213180401660825402705107803661116912097973122805333963998486329399298610252127814838721821397493 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanH0) + ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P02AtanUp - q11EdgeS001G022082P02AtanDown)) = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P02AtanSeries.lo = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9543ef2abc2d5569
  have hBridge52 : q11EdgeS001G022082P02AtanSeries.hi = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6effaa61d8ceb652
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanH0) - ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) / (13 : Rat))) = q11EdgeS001G022082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanH0) + ((q11EdgeS001G022082P02AtanDown * q11EdgeS001G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P02AtanUp - q11EdgeS001G022082P02AtanDown)) = q11EdgeS001G022082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_192de6ca889ff344 : q11EdgeS001G022082P02AtanShifted.lo = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf4311499c5c448b : q11EdgeS001G022082P02AtanShifted.hi = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanShifted_exact : atanS q11EdgeS001G022082P02AtanReduced = q11EdgeS001G022082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P02AtanReduced q11EdgeS001G022082P02AtanRatio q11EdgeS001G022082P02AtanIndex q11EdgeS001G022082P02AtanSeries q11EdgeS001G022082P02AtanShifted
    q11EdgeS001G022082P02AtanIndex_exact q11EdgeS001G022082P02AtanRatio_exact q11EdgeS001G022082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02AtanSeries.lo = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9543ef2abc2d5569
  have hBridge5 : q11EdgeS001G022082P02AtanSeries.hi = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6effaa61d8ceb652
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P02AtanSeries.lo) = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P02AtanSeries.hi) = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P02AtanShifted.lo = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_192de6ca889ff344
  have hBridge17 : q11EdgeS001G022082P02AtanShifted.hi = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4311499c5c448b
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P02AtanSeries.lo) = q11EdgeS001G022082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P02AtanSeries.hi) = q11EdgeS001G022082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f4e96b26578277a7 : q11EdgeS001G022082P02AtanPositive.lo = N3.frac (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b8e50dc91f61332 : q11EdgeS001G022082P02AtanPositive.hi = N3.frac (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P02AtanPositive_exact : atanP q11EdgeS001G022082P02AtanMagnitude = q11EdgeS001G022082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P02AtanMagnitude q11EdgeS001G022082P02AtanReduced q11EdgeS001G022082P02AtanShifted q11EdgeS001G022082P02AtanPositive
    q11EdgeS001G022082P02AtanReduced_exact q11EdgeS001G022082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02AtanMagnitude = N3.frac (595282369803031762181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (595282369803031762181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560951225090531762180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P02AtanShifted.lo = N3.frac (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_192de6ca889ff344
  have hBridge24 : q11EdgeS001G022082P02AtanShifted.hi = N3.frac (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4311499c5c448b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (155324803358038104090884964257806061562345176387598676537423143033401987367784207444144626908595956588017040054961738513400474935613695453436935903943709173 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P02AtanShifted.hi) = N3.frac (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (155324803355585868098668427250539157910537307544706287797066658543842422020508356944413138992886429577938977378609569082882339431651332303591054345469046283 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P02AtanShifted.lo) = N3.frac (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P02AtanPositive.lo = N3.frac (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4e96b26578277a7
  have hBridge46 : q11EdgeS001G022082P02AtanPositive.hi = N3.frac (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b8e50dc91f61332
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P02AtanShifted.hi) = q11EdgeS001G022082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P02AtanShifted.lo) = q11EdgeS001G022082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P02AtanValue_exact : atanI q11EdgeS001G022082P02AtanArgument = q11EdgeS001G022082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P02AtanArgument q11EdgeS001G022082P02AtanMagnitude q11EdgeS001G022082P02AtanPositive q11EdgeS001G022082P02AtanValue
    q11EdgeS001G022082P02AtanMagnitude_exact q11EdgeS001G022082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02AtanArgument = N3.frac (595282369803031762181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (595282369803031762181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595282369803031762181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P02AtanPositive.lo = N3.frac (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4e96b26578277a7
  have hBridge10 : q11EdgeS001G022082P02AtanPositive.hi = N3.frac (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b8e50dc91f61332
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1663767917974 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35514070861253051947966574188736189946762199113655564327135551377079638636911628257579426100302684909232783716597366079593950387315671598759816320510695106028751896444928 rfl
  have hInt13 : (77817872698438288393645164200545903870536961602128370171504427710688825459567284347615931986933256186858114670051901112287494308578385527330219478075902569069619035059103 : Int) * 1099511627776 < ((1663767917974 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15912366057232477674921305935984514507617907249350104423657856713004885239709662662034448519124056426865741215924238063336501384834651898061885522842904893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P02AtanPositive.lo) = N3.frac (1663767917974) 1099511627776 := root129_rdn_cert (1663767917974 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1663767917976 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35514750380976299338535739837791845597844779326835140579932249139199142135516641257075278213883732792508651431760422309067024316822082076901007026826943887170034410192895 rfl
  have hInt17 : (77817872698485061083573174547660969909226960024566174833996140339854156792275334840285964590060211957291718380695424769348658157910685838348023469543058736915360845057121 : Int) * 1099511627776 ≤ (1663767917976 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15911686537509230284352140286928858856535327036170528170861158950885381741104649662538596405543008543589873500761181833863427455328241419920694816526656112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G022082P02AtanPositive.hi) = N3.frac (1663767917976) 1099511627776 := root129_rup_cert (1663767917976 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P02AtanValue.lo = N3.frac (831883958987) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G022082P02AtanValue.hi = N3.frac (207970989747) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663767917974 : Int) * 549755813888 = (831883958987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P02AtanPositive.lo) = q11EdgeS001G022082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663767917976 : Int) * 137438953472 = (207970989747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P02AtanPositive.hi) = q11EdgeS001G022082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P02 : EV := ⟨⟨((-280994280587 : Rat) / 549755813888), ((-561988561171 : Rat) / 1099511627776)⟩, ⟨((1415715427129 : Rat) / 2199023255552), ((1415715427131 : Rat) / 2199023255552)⟩, ⟨((831883958987 : Rat) / 549755813888), ((207970989747 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G022082P02AtU_exact : edge q11EdgeS001G022082P02U q11EdgeS001G022082Y = q11EdgeS001G022082P02 := by
  refine q11Edge082_exact q11EdgeS001G022082P02U q11EdgeS001G022082Y q11EdgeS001G022082P02LogArgument q11EdgeS001G022082P02AtanArgument q11EdgeS001G022082P02LogValue q11EdgeS001G022082P02AtanValue q11EdgeS001G022082P02
    q11EdgeS001G022082P02LogArgument_exact q11EdgeS001G022082P02AtanArgument_exact q11EdgeS001G022082P02LogValue_exact q11EdgeS001G022082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P02U = N3.frac (595282369803031762181) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (595282369803031762181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595282369803031762181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P02LogValue.lo = N3.frac (1415715427129) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082P02LogValue.hi = N3.frac (1415715427131) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1415715427129 : Int) * (2199023255552 : Int) = (1415715427129 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) = N3.frac (1415715427129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1415715427131 : Int) * (2199023255552 : Int) = (1415715427131 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) = N3.frac (1415715427131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P02AtanValue.lo = N3.frac (831883958987) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G022082P02AtanValue.hi = N3.frac (207970989747) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1415715427129 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783307828423 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) - (1 : Rat)) = N3.frac (-783307828423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595282369803031762181 : Int) * (-783307828423 : Int) * (688776326385117682757732925440000 : Int) = (-466289340388910039875694088270563 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) - (1 : Rat))) = N3.frac (-466289340388910039875694088270563) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (831883958987 : Int) * (1076213009976746379308957696 : Int) = (178497053624938199413984375 : Int) * 62643841955388569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.lo) = N3.frac (178497053624938199413984375) (1076213009976746379308957696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-466289340388910039875694088270563 : Int) * 1076213009976746379308957696 + (178497053624938199413984375 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-352051226068949592250744088270563 : Int) * 688776326385117682757732925440000 * 1076213009976746379308957696 := rfl
  have hBridge57 : ((q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.lo)) = N3.frac (-352051226068949592250744088270563) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1415715427131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783307828421 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) - (1 : Rat)) = N3.frac (-783307828421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595282369803031762181 : Int) * (-783307828421 : Int) * (688776326385117682757732925440000 : Int) = (-466289340387719475136088024746201 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) - (1 : Rat))) = N3.frac (-466289340387719475136088024746201) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269053252494186594827239424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (207970989747 : Int) * (269053252494186594827239424 : Int) = (44624263406288192267109375 : Int) * 62643841955388569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.hi) = N3.frac (44624263406288192267109375) (269053252494186594827239424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269053252494186594827239424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-466289340387719475136088024746201 : Int) * 269053252494186594827239424 + (44624263406288192267109375 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-352051226067621702932288024746201 : Int) * 688776326385117682757732925440000 * 269053252494186594827239424 := rfl
  have hBridge77 : ((q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.hi)) = N3.frac (-352051226067621702932288024746201) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-561988561174 : Int) * 688776326385117682757732925440000 ≤ (-352051226068949592250744088270563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278367353576207148615668032602112 rfl
  have hInt80 : (-352051226068949592250744088270563 : Int) * 1099511627776 < ((-561988561174 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410408972808910534142064892837887 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.lo))) = N3.frac (-561988561174) 1099511627776 := root129_rdn_cert (-561988561174 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-561988561171 : Int)-1) * 688776326385117682757732925440000 < (-352051226067621702932288024746201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360844446847961427908724233601023 rfl
  have hInt84 : (-352051226067621702932288024746201 : Int) * 1099511627776 ≤ (-561988561171 : Int) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327931879537156254849008691838976 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.hi))) = N3.frac (-561988561171) 1099511627776 := root129_rup_cert (-561988561171 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P02.g.lo = N3.frac (-280994280587) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-561988561174 : Int) * 549755813888 = (-280994280587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.lo))) = q11EdgeS001G022082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P02.g.hi = N3.frac (-561988561171) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-561988561171 : Int) * 1099511627776 = (-561988561171 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P02AtanValue.hi))) = q11EdgeS001G022082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P02.l.lo = N3.frac (1415715427129) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415715427129 : Int) * 2199023255552 = (1415715427129 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.lo) = q11EdgeS001G022082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P02.l.hi = N3.frac (1415715427131) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1415715427131 : Int) * 2199023255552 = (1415715427131 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P02LogValue.hi) = q11EdgeS001G022082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P02.a.lo = N3.frac (831883958987) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831883958987 : Int) * 549755813888 = (831883958987 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G022082P02AtanValue.lo = q11EdgeS001G022082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P02.a.hi = N3.frac (207970989747) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207970989747 : Int) * 137438953472 = (207970989747 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G022082P02AtanValue.hi = q11EdgeS001G022082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P02_exact : edge (q11EdgeS001G022082X - pinnedEdge 2) q11EdgeS001G022082Y = q11EdgeS001G022082P02 := by
  rw [q11EdgeS001G022082P02U_exact]
  exact q11EdgeS001G022082P02AtU_exact

end Li2Lean.P0.Q11Data
end
