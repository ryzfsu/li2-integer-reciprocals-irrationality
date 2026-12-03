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
def q11EdgeS001G022082E2U : Rat := ((125453555137617494681 : Rat) / 313219209776942845000)
def q11EdgeS001G022082E2LogArgument : Rat := ((16917221993937849602444906752275063291761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082E2AtanArgument : Rat := ((125453555137617494681 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082E2U_exact : q11EdgeS001G022082X - 2 = q11EdgeS001G022082E2U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 1 - (2 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (125453555137617494681 : Int) * 313219209776942845000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082X - (2 : Rat)) = N3.frac (125453555137617494681) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082E2U = N3.frac (125453555137617494681) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125453555137617494681 : Int) * 313219209776942845000 = (125453555137617494681 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X - (2 : Rat)) = q11EdgeS001G022082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082E2LogArgument_exact : q11EdgeS001G022082E2U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082E2LogArgument := by
  have hBridge1 : q11EdgeS001G022082E2U = N3.frac (125453555137617494681) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125453555137617494681 : Int) * (125453555137617494681 : Int) * (98106273373292528301859394396694025000000 : Int) = (15738594496667232894788656752275063291761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082E2U * q11EdgeS001G022082E2U) = N3.frac (15738594496667232894788656752275063291761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2U ^ 2) = (q11EdgeS001G022082E2U * q11EdgeS001G022082E2U) := pow_two q11EdgeS001G022082E2U
  have hBridge8 : (q11EdgeS001G022082E2U ^ 2) = N3.frac (15738594496667232894788656752275063291761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((15738594496667232894788656752275063291761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (16917221993937849602444906752275063291761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082E2U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (16917221993937849602444906752275063291761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082E2LogArgument = N3.frac (16917221993937849602444906752275063291761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16917221993937849602444906752275063291761 : Int) * 98106273373292528301859394396694025000000 = (16917221993937849602444906752275063291761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082E2U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082E2AtanArgument_exact : q11EdgeS001G022082E2U / q11EdgeS001G022082Y = q11EdgeS001G022082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G022082E2U = N3.frac (125453555137617494681) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (125453555137617494681 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (125453555137617494681 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082E2U / q11EdgeS001G022082Y) = N3.frac (125453555137617494681) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082E2AtanArgument = N3.frac (125453555137617494681) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125453555137617494681 : Int) * 34331144712500000000 = (125453555137617494681 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082E2U / q11EdgeS001G022082Y) = q11EdgeS001G022082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082E2LogK : Int := -2
def q11EdgeS001G022082E2LogDown : Rat := ((758389108155 : Rat) / 1099511627776)
def q11EdgeS001G022082E2LogUp : Rat := ((189597277039 : Rat) / 274877906944)
def q11EdgeS001G022082E2LogY : Rat := ((-341122519621 : Rat) / 1857900735931)
theorem q11EdgeS001G022082E2LogK_exact : logRed q11EdgeS001G022082E2LogArgument = q11EdgeS001G022082E2LogK := by
  have hBridge1 : q11EdgeS001G022082E2LogArgument = N3.frac (16917221993937849602444906752275063291761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (36821408540547419506344623056733370989841 : Int) * 16917221993937849602444906752275063291761 + (-6349399696793459016410241110575942978094 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082E2LogArgument.num = (16917221993937849602444906752275063291761 : Int) ∧ q11EdgeS001G022082E2LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (36821408540547419506344623056733370989841) (-6349399696793459016410241110575942978094) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16917221993937849602444906752275063291761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16917221993937849602444906752275063291761 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16917221993937849602444906752275063291761 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12263284171661566037732424299586753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16917221993937849602444906752275063291761 : Int) * 8 * (12263284171661566037732424299586753125000 : Int) = (16917221993937849602444906752275063291761 : Int) * 98106273373292528301859394396694025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G022082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16917221993937849602444906752275063291761) (12263284171661566037732424299586753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12263284171661566037732424299586753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12263284171661566037732424299586753124999 rfl
  have hInt42 : (4 : Int) * 12263284171661566037732424299586753125000 < (16917221993937849602444906752275063291761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1698529295167284656405023058478177375282 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G022082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16917221993937849602444906752275063291761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G022082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G022082E2LogDown_exact : rdn (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK) = q11EdgeS001G022082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G022082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G022082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G022082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G022082E2LogArgument = N3.frac (16917221993937849602444906752275063291761) (98106273373292528301859394396694025000000) := rfl
  have hInt11 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16917221993937849602444906752275063291761 : Int) * 4 * (24526568343323132075464848599173506250000 : Int) = (16917221993937849602444906752275063291761 : Int) * 98106273373292528301859394396694025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK) = N3.frac (16917221993937849602444906752275063291761) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24526568343323132075464848599173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (758389108155 : Int) * 24526568343323132075464848599173506250000 ≤ (16917221993937849602444906752275063291761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7067436868213206375191956175743450803536 rfl
  have hInt19 : (16917221993937849602444906752275063291761 : Int) * 1099511627776 < ((758389108155 : Int)+1) * 24526568343323132075464848599173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17459131475109925700272892423430055446463 rfl
  have hBridge20 : (rdn (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK)) = N3.frac (758389108155) 1099511627776 := root129_rdn_cert (758389108155 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G022082E2LogDown = N3.frac (758389108155) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (758389108155 : Int) * 1099511627776 = (758389108155 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK)) = q11EdgeS001G022082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G022082E2LogUp_exact : rup (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK) = q11EdgeS001G022082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G022082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G022082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G022082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G022082E2LogArgument = N3.frac (16917221993937849602444906752275063291761) (98106273373292528301859394396694025000000) := rfl
  have hInt18 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16917221993937849602444906752275063291761 : Int) * 4 * (24526568343323132075464848599173506250000 : Int) = (16917221993937849602444906752275063291761 : Int) * 98106273373292528301859394396694025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK) = N3.frac (16917221993937849602444906752275063291761) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24526568343323132075464848599173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((758389108156 : Int)-1) * 24526568343323132075464848599173506250000 < (16917221993937849602444906752275063291761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7067436868213206375191956175743450803535 rfl
  have hInt26 : (16917221993937849602444906752275063291761 : Int) * 1099511627776 ≤ (758389108156 : Int) * 24526568343323132075464848599173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17459131475109925700272892423430055446464 rfl
  have hBridge27 : (rup (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK)) = N3.frac (758389108156) 1099511627776 := root129_rup_cert (758389108156 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G022082E2LogUp = N3.frac (189597277039) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (758389108156 : Int) * 274877906944 = (189597277039 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G022082E2LogArgument / pow2z q11EdgeS001G022082E2LogK)) = q11EdgeS001G022082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G022082E2LogY_exact : logCoordinate q11EdgeS001G022082E2LogDown = q11EdgeS001G022082E2LogY := by
  have hBridge1 : q11EdgeS001G022082E2LogDown = N3.frac (758389108155) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((758389108155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-341122519621 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082E2LogDown - (1 : Rat)) = N3.frac (-341122519621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((758389108155 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1857900735931 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082E2LogDown + (1 : Rat)) = N3.frac (1857900735931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-341122519621 : Int) * 1099511627776 * (1857900735931 : Int) = (-341122519621 : Int) * 1099511627776 * (1857900735931 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082E2LogDown - (1 : Rat)) / (q11EdgeS001G022082E2LogDown + (1 : Rat))) = N3.frac (-341122519621) (1857900735931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082E2LogDown = ((q11EdgeS001G022082E2LogDown - (1 : Rat)) / (q11EdgeS001G022082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082E2LogDown = N3.frac (-341122519621) (1857900735931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt23 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-341122519621 : Int) * 1857900735931 = (-341122519621 : Int) * 1857900735931 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082E2LogDown = q11EdgeS001G022082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082E2LogH0 : Rat := ((1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388 : Rat) / 1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465)
def q11EdgeS001G022082E2LogH1 : Rat := ((167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003 : Rat) / 491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065)
def q11EdgeS001G022082E2LogH2 : Rat := ((29206330948139129946444151065168526204560972180069761796746010351773442437728 : Rat) / 142507683146901945947163900677223533969508156960909641589520197296084192515665)
def q11EdgeS001G022082E2LogH3 : Rat := ((1211355480814549855315421050821998077809876133868159 : Rat) / 8257018576027499875991361962723788440459836722586853)
def q11EdgeS001G022082E2LogH4 : Rat := ((39017027750835681108657140 : Rat) / 341727719312722188049239339)
def q11EdgeS001G022082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082E2LogP1 : Rat := ((116364573392579529983641 : Rat) / 3451795144572951394436761)
def q11EdgeS001G022082E2LogP2 : Rat := ((13540713940837027904292851262762482937727616881 : Rat) / 11914889720097402418457953770164196883780428171121)
def q11EdgeS001G022082E2LogP3 : Rat := ((1575659401156455129208858186049886719077335028183752457784759845443721 : Rat) / 41127758483954385554737056472503184406784460883379405942141471081120979081)
def q11EdgeS001G022082E2LogP4 : Rat := ((183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161 : Rat) / 141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641)
def q11EdgeS001G022082E2LogP5 : Rat := ((21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201 : Rat) / 490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801)
def q11EdgeS001G022082E2LogP6 : Rat := ((2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841 : Rat) / 1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561)
theorem q11EdgeS001G022082E2LogH6_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 6 0 = q11EdgeS001G022082E2LogH6 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082E2LogH5_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 5 1 = q11EdgeS001G022082E2LogH5 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116364573392579529983641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3451795144572951394436761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH6)) = q11EdgeS001G022082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 5 0 q11EdgeS001G022082E2LogH6 q11EdgeS001G022082E2LogH5 q11EdgeS001G022082E2LogH6_exact hBridge32
theorem q11EdgeS001G022082E2LogH4_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 4 2 = q11EdgeS001G022082E2LogH4 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH4 = N3.frac (39017027750835681108657140) (341727719312722188049239339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37969746590302465338804371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116364573392579529983641 : Int) * (1 : Int) * (37969746590302465338804371 : Int) = (116364573392579529983641 : Int) * 3451795144572951394436761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH5) = N3.frac (116364573392579529983641) (37969746590302465338804371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37969746590302465338804371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341727719312722188049239339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37969746590302465338804371 + (116364573392579529983641 : Int) * 9) * (341727719312722188049239339 : Int) = (39017027750835681108657140 : Int) * 9 * 37969746590302465338804371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH5)) = N3.frac (39017027750835681108657140) (341727719312722188049239339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341727719312722188049239339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341727719312722188049239339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39017027750835681108657140 : Int) * 341727719312722188049239339 = (39017027750835681108657140 : Int) * 341727719312722188049239339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH5)) = q11EdgeS001G022082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 4 1 q11EdgeS001G022082E2LogH5 q11EdgeS001G022082E2LogH4 q11EdgeS001G022082E2LogH5_exact hBridge32
theorem q11EdgeS001G022082E2LogH3_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 3 3 = q11EdgeS001G022082E2LogH3 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH3 = N3.frac (1211355480814549855315421050821998077809876133868159) (8257018576027499875991361962723788440459836722586853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E2LogH4 = N3.frac (39017027750835681108657140) (341727719312722188049239339) := rfl
  have hInt19 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341727719312722188049239339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1179574082289642839427337423246255491494262388940979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116364573392579529983641 : Int) * (39017027750835681108657140 : Int) * (1179574082289642839427337423246255491494262388940979 : Int) = (4540199789272430841154803939391798045087677846740 : Int) * 3451795144572951394436761 * 341727719312722188049239339 := rfl
  have hBridge23 : ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH4) = N3.frac (4540199789272430841154803939391798045087677846740) (1179574082289642839427337423246255491494262388940979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1179574082289642839427337423246255491494262388940979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8257018576027499875991361962723788440459836722586853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1179574082289642839427337423246255491494262388940979 + (4540199789272430841154803939391798045087677846740 : Int) * 7) * (8257018576027499875991361962723788440459836722586853 : Int) = (1211355480814549855315421050821998077809876133868159 : Int) * 7 * 1179574082289642839427337423246255491494262388940979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH4)) = N3.frac (1211355480814549855315421050821998077809876133868159) (8257018576027499875991361962723788440459836722586853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8257018576027499875991361962723788440459836722586853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8257018576027499875991361962723788440459836722586853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1211355480814549855315421050821998077809876133868159 : Int) * 8257018576027499875991361962723788440459836722586853 = (1211355480814549855315421050821998077809876133868159 : Int) * 8257018576027499875991361962723788440459836722586853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH4)) = q11EdgeS001G022082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 3 2 q11EdgeS001G022082E2LogH4 q11EdgeS001G022082E2LogH3 q11EdgeS001G022082E2LogH4_exact hBridge32
theorem q11EdgeS001G022082E2LogH2_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 2 4 = q11EdgeS001G022082E2LogH2 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH2 = N3.frac (29206330948139129946444151065168526204560972180069761796746010351773442437728) (142507683146901945947163900677223533969508156960909641589520197296084192515665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E2LogH3 = N3.frac (1211355480814549855315421050821998077809876133868159) (8257018576027499875991361962723788440459836722586853) := rfl
  have hInt19 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8257018576027499875991361962723788440459836722586853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28501536629380389189432780135444706793901631392181928317904039459216838503133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116364573392579529983641 : Int) * (1211355480814549855315421050821998077809876133868159 : Int) * (28501536629380389189432780135444706793901631392181928317904039459216838503133 : Int) = (140958863751748151402274185944763882131868157577566695768394178511320786919 : Int) * 3451795144572951394436761 * 8257018576027499875991361962723788440459836722586853 := rfl
  have hBridge23 : ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH3) = N3.frac (140958863751748151402274185944763882131868157577566695768394178511320786919) (28501536629380389189432780135444706793901631392181928317904039459216838503133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28501536629380389189432780135444706793901631392181928317904039459216838503133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142507683146901945947163900677223533969508156960909641589520197296084192515665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28501536629380389189432780135444706793901631392181928317904039459216838503133 + (140958863751748151402274185944763882131868157577566695768394178511320786919 : Int) * 5) * (142507683146901945947163900677223533969508156960909641589520197296084192515665 : Int) = (29206330948139129946444151065168526204560972180069761796746010351773442437728 : Int) * 5 * 28501536629380389189432780135444706793901631392181928317904039459216838503133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH3)) = N3.frac (29206330948139129946444151065168526204560972180069761796746010351773442437728) (142507683146901945947163900677223533969508156960909641589520197296084192515665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142507683146901945947163900677223533969508156960909641589520197296084192515665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142507683146901945947163900677223533969508156960909641589520197296084192515665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29206330948139129946444151065168526204560972180069761796746010351773442437728 : Int) * 142507683146901945947163900677223533969508156960909641589520197296084192515665 = (29206330948139129946444151065168526204560972180069761796746010351773442437728 : Int) * 142507683146901945947163900677223533969508156960909641589520197296084192515665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH3)) = q11EdgeS001G022082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 2 3 q11EdgeS001G022082E2LogH3 q11EdgeS001G022082E2LogH2 q11EdgeS001G022082E2LogH3_exact hBridge32
theorem q11EdgeS001G022082E2LogH1_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 1 5 = q11EdgeS001G022082E2LogH1 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH1 = N3.frac (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003) (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E2LogH2 = N3.frac (29206330948139129946444151065168526204560972180069761796746010351773442437728) (142507683146901945947163900677223533969508156960909641589520197296084192515665) := rfl
  have hInt19 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142507683146901945947163900677223533969508156960909641589520197296084192515665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116364573392579529983641 : Int) * (29206330948139129946444151065168526204560972180069761796746010351773442437728 : Int) * (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) = (3398582241142702676976614148049192694452027701102835336304511793522439462047682525484650763001207648 : Int) * 3451795144572951394436761 * 142507683146901945947163900677223533969508156960909641589520197296084192515665 := rfl
  have hBridge23 : ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH2) = N3.frac (3398582241142702676976614148049192694452027701102835336304511793522439462047682525484650763001207648) (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 + (3398582241142702676976614148049192694452027701102835336304511793522439462047682525484650763001207648 : Int) * 3) * (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) = (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003 : Int) * 3 * 491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH2)) = N3.frac (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003) (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003 : Int) * 491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 = (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003 : Int) * 491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH2)) = q11EdgeS001G022082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 1 4 q11EdgeS001G022082E2LogH2 q11EdgeS001G022082E2LogH1 q11EdgeS001G022082E2LogH2_exact hBridge32
theorem q11EdgeS001G022082E2LogH0_exact : hsum (q11EdgeS001G022082E2LogY ^ 2) 0 6 = q11EdgeS001G022082E2LogH0 := by
  have hBridge1 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt2 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge6 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge8 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E2LogH0 = N3.frac (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388) (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E2LogH1 = N3.frac (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003) (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065) := rfl
  have hInt19 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116364573392579529983641 : Int) * (167367691824748286490823416761516777365048467876829028205193376165424164376367846080554536294449328003 : Int) * (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) = (19475670058887554980992891918166691676946928359075139446493093497072473353264517960920510435500038727017104855992682033198923 : Int) * 3451795144572951394436761 * 491907328750816751441540407840402754011789320527178578606666593115705174742960490665209656594344361065 := rfl
  have hBridge23 : ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH1) = N3.frac (19475670058887554980992891918166691676946928359075139446493093497072473353264517960920510435500038727017104855992682033198923) (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 + (19475670058887554980992891918166691676946928359075139446493093497072473353264517960920510435500038727017104855992682033198923 : Int) * 1) * (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) = (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388 : Int) * 1 * 1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH1)) = N3.frac (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388) (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388 : Int) * 1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 = (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388 : Int) * 1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082E2LogY ^ 2) * q11EdgeS001G022082E2LogH1)) = q11EdgeS001G022082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 0 5 q11EdgeS001G022082E2LogH1 q11EdgeS001G022082E2LogH0 q11EdgeS001G022082E2LogH1_exact hBridge32
theorem q11EdgeS001G022082E2LogP0_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082E2LogP0 := by
  have hBridge1 : q11EdgeS001G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082E2LogP1_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082E2LogP1 := by
  have hBridge1 : q11EdgeS001G022082E2LogP1 = N3.frac (116364573392579529983641) (3451795144572951394436761) := rfl
  have hBridge2 : q11EdgeS001G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt4 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge8 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge10 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116364573392579529983641 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1 * 3451795144572951394436761 := rfl
  have hBridge15 : (q11EdgeS001G022082E2LogP0 * (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116364573392579529983641 : Int) * 3451795144572951394436761 = (116364573392579529983641 : Int) * 3451795144572951394436761 := rfl
  have hBridge19 : (q11EdgeS001G022082E2LogP0 * (q11EdgeS001G022082E2LogY ^ 2)) = q11EdgeS001G022082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 0 q11EdgeS001G022082E2LogP0 q11EdgeS001G022082E2LogP1 q11EdgeS001G022082E2LogP0_exact hBridge19
theorem q11EdgeS001G022082E2LogP2_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082E2LogP2 := by
  have hBridge1 : q11EdgeS001G022082E2LogP2 = N3.frac (13540713940837027904292851262762482937727616881) (11914889720097402418457953770164196883780428171121) := rfl
  have hBridge2 : q11EdgeS001G022082E2LogP1 = N3.frac (116364573392579529983641) (3451795144572951394436761) := rfl
  have hBridge3 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt4 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge8 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge10 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge9.trans hBridge8
  have hInt11 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11914889720097402418457953770164196883780428171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116364573392579529983641 : Int) * (116364573392579529983641 : Int) * (11914889720097402418457953770164196883780428171121 : Int) = (13540713940837027904292851262762482937727616881 : Int) * 3451795144572951394436761 * 3451795144572951394436761 := rfl
  have hBridge15 : (q11EdgeS001G022082E2LogP1 * (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (13540713940837027904292851262762482937727616881) (11914889720097402418457953770164196883780428171121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11914889720097402418457953770164196883780428171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11914889720097402418457953770164196883780428171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13540713940837027904292851262762482937727616881 : Int) * 11914889720097402418457953770164196883780428171121 = (13540713940837027904292851262762482937727616881 : Int) * 11914889720097402418457953770164196883780428171121 := rfl
  have hBridge19 : (q11EdgeS001G022082E2LogP1 * (q11EdgeS001G022082E2LogY ^ 2)) = q11EdgeS001G022082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 1 q11EdgeS001G022082E2LogP1 q11EdgeS001G022082E2LogP2 q11EdgeS001G022082E2LogP1_exact hBridge19
theorem q11EdgeS001G022082E2LogP3_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082E2LogP3 := by
  have hBridge1 : q11EdgeS001G022082E2LogP3 = N3.frac (1575659401156455129208858186049886719077335028183752457784759845443721) (41127758483954385554737056472503184406784460883379405942141471081120979081) := rfl
  have hBridge2 : q11EdgeS001G022082E2LogP2 = N3.frac (13540713940837027904292851262762482937727616881) (11914889720097402418457953770164196883780428171121) := rfl
  have hBridge3 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt4 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge8 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge10 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge9.trans hBridge8
  have hInt11 : (11914889720097402418457953770164196883780428171121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41127758483954385554737056472503184406784460883379405942141471081120979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13540713940837027904292851262762482937727616881 : Int) * (116364573392579529983641 : Int) * (41127758483954385554737056472503184406784460883379405942141471081120979081 : Int) = (1575659401156455129208858186049886719077335028183752457784759845443721 : Int) * 11914889720097402418457953770164196883780428171121 * 3451795144572951394436761 := rfl
  have hBridge15 : (q11EdgeS001G022082E2LogP2 * (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (1575659401156455129208858186049886719077335028183752457784759845443721) (41127758483954385554737056472503184406784460883379405942141471081120979081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41127758483954385554737056472503184406784460883379405942141471081120979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41127758483954385554737056472503184406784460883379405942141471081120979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1575659401156455129208858186049886719077335028183752457784759845443721 : Int) * 41127758483954385554737056472503184406784460883379405942141471081120979081 = (1575659401156455129208858186049886719077335028183752457784759845443721 : Int) * 41127758483954385554737056472503184406784460883379405942141471081120979081 := rfl
  have hBridge19 : (q11EdgeS001G022082E2LogP2 * (q11EdgeS001G022082E2LogY ^ 2)) = q11EdgeS001G022082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 2 q11EdgeS001G022082E2LogP2 q11EdgeS001G022082E2LogP3 q11EdgeS001G022082E2LogP2_exact hBridge19
theorem q11EdgeS001G022082E2LogP4_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082E2LogP4 := by
  have hBridge1 : q11EdgeS001G022082E2LogP4 = N3.frac (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161) (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641) := rfl
  have hBridge2 : q11EdgeS001G022082E2LogP3 = N3.frac (1575659401156455129208858186049886719077335028183752457784759845443721) (41127758483954385554737056472503184406784460883379405942141471081120979081) := rfl
  have hBridge3 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt4 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge8 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge10 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge9.trans hBridge8
  have hInt11 : (41127758483954385554737056472503184406784460883379405942141471081120979081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1575659401156455129208858186049886719077335028183752457784759845443721 : Int) * (116364573392579529983641 : Int) * (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 : Int) = (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161 : Int) * 41127758483954385554737056472503184406784460883379405942141471081120979081 * 3451795144572951394436761 := rfl
  have hBridge15 : (q11EdgeS001G022082E2LogP3 * (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161) (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161 : Int) * 141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 = (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161 : Int) * 141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 := rfl
  have hBridge19 : (q11EdgeS001G022082E2LogP3 * (q11EdgeS001G022082E2LogY ^ 2)) = q11EdgeS001G022082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 3 q11EdgeS001G022082E2LogP3 q11EdgeS001G022082E2LogP4 q11EdgeS001G022082E2LogP3_exact hBridge19
theorem q11EdgeS001G022082E2LogP5_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082E2LogP5 := by
  have hBridge1 : q11EdgeS001G022082E2LogP5 = N3.frac (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201) (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801) := rfl
  have hBridge2 : q11EdgeS001G022082E2LogP4 = N3.frac (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161) (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641) := rfl
  have hBridge3 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt4 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge8 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge10 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge9.trans hBridge8
  have hInt11 : (141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183350934027578234424355009584633993821194418195577442467352275110032444526400745319516168161 : Int) * (116364573392579529983641 : Int) * (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 : Int) = (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201 : Int) * 141964597042082756548785110487850722658525056429200166986050964824157337588155985761965268858396641 * 3451795144572951394436761 := rfl
  have hBridge15 : (q11EdgeS001G022082E2LogP4 * (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201) (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201 : Int) * 490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 = (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201 : Int) * 490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 := rfl
  have hBridge19 : (q11EdgeS001G022082E2LogP4 * (q11EdgeS001G022082E2LogY ^ 2)) = q11EdgeS001G022082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 4 q11EdgeS001G022082E2LogP4 q11EdgeS001G022082E2LogP5 q11EdgeS001G022082E2LogP4_exact hBridge19
theorem q11EdgeS001G022082E2LogP6_exact : (q11EdgeS001G022082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082E2LogP6 := by
  have hBridge1 : q11EdgeS001G022082E2LogP6 = N3.frac (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841) (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561) := rfl
  have hBridge2 : q11EdgeS001G022082E2LogP5 = N3.frac (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201) (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801) := rfl
  have hBridge3 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hInt4 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge8 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge10 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge9.trans hBridge8
  have hInt11 : (490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21335553219250134975492203869512799931221011737864180810067834888931198549264629444387703903828927584364379335054201 : Int) * (116364573392579529983641 : Int) * (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 : Int) = (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841 : Int) * 490032706771116836537144834878152760363049585237532602750538796267305684762806020461711207796170698499096160857729729319801 * 3451795144572951394436761 := rfl
  have hBridge15 : (q11EdgeS001G022082E2LogP5 * (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841) (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841 : Int) * 1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 = (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841 : Int) * 1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 := rfl
  have hBridge19 : (q11EdgeS001G022082E2LogP5 * (q11EdgeS001G022082E2LogY ^ 2)) = q11EdgeS001G022082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2LogY ^ 2) 5 q11EdgeS001G022082E2LogP5 q11EdgeS001G022082E2LogP6 q11EdgeS001G022082E2LogP5_exact hBridge19
def q11EdgeS001G022082E2LogPositive : QI := ⟨((-1932632652431 : Rat) / 1099511627776), ((-966316325601 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082E2LogPositive_exact : logPos q11EdgeS001G022082E2LogArgument q11EdgeS001G022082E2LogK = q11EdgeS001G022082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082E2LogArgument q11EdgeS001G022082E2LogK q11EdgeS001G022082E2LogDown q11EdgeS001G022082E2LogUp q11EdgeS001G022082E2LogY q11EdgeS001G022082E2LogH0 q11EdgeS001G022082E2LogP6 q11EdgeS001G022082E2LogPositive
    q11EdgeS001G022082E2LogDown_exact q11EdgeS001G022082E2LogUp_exact q11EdgeS001G022082E2LogY_exact q11EdgeS001G022082E2LogH0_exact q11EdgeS001G022082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E2LogDown = N3.frac (758389108155) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082E2LogUp = N3.frac (189597277039) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G022082E2LogY = N3.frac (-341122519621) (1857900735931) := rfl
  have hBridge7 : q11EdgeS001G022082E2LogH0 = N3.frac (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388) (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465) := rfl
  have hBridge8 : q11EdgeS001G022082E2LogP6 = N3.frac (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841) (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (758389108155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758389108154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1857900735931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1857900735930 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-341122519621 : Int) * 1 < (0 : Int) * 1857900735931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341122519620 rfl
  have hBridge16 : q11EdgeS001G022082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082E2LogY) = N3.frac (341122519621) (1857900735931) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-341122519621) (1857900735931))
  have hInt18 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-341122519621 : Int) * (1717438999020807393582199744770966006334913741207125607977110022563286671056387378860749845449231509026385302228026194126309388 : Int) * (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) = (-585857118641345969904505801911975043647105622982270221432183267790720510161680276442802899781028192997224558865985880421953929160346501948 : Int) * 1857900735931 * 1697963328961919838601206852852799314657966812848050468530616929066214197703122860899829335013731470299368197372033512093110465 := rfl
  have hBridge22 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0) = N3.frac (-585857118641345969904505801911975043647105622982270221432183267790720510161680276442802899781028192997224558865985880421953929160346501948) (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-585857118641345969904505801911975043647105622982270221432183267790720510161680276442802899781028192997224558865985880421953929160346501948 : Int) * (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) = (-1171714237282691939809011603823950087294211245964540442864366535581441020323360552885605799562056385994449117731971760843907858320693003896 : Int) * 1 * 3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) = N3.frac (-1171714237282691939809011603823950087294211245964540442864366535581441020323360552885605799562056385994449117731971760843907858320693003896) (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3142625193855096194824023745202114713515338545381677561540408102991079469054318394982701049976627405502656721381542532748519310627391651672220970617888124181291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341122519621 : Int) * (2482702548452718791369692394106382637724401762385970552058696483116711100505710487158367007053952086666069621044671992965846871563378325841 : Int) * (3142625193855096194824023745202114713515338545381677561540408102991079469054318394982701049976627405502656721381542532748519310627391651672220970617888124181291 : Int) = (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * 1857900735931 * 1691492517914481938479690122129976556477507594775303208437882886103390503310211477149178351959014839309385334833028518081171737247749549060039604561 := rfl
  have hBridge32 : ((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) = N3.frac (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261) (3142625193855096194824023745202114713515338545381677561540408102991079469054318394982701049976627405502656721381542532748519310627391651672220970617888124181291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1857900735931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-341122519621 : Int) * (-341122519621 : Int) * (3451795144572951394436761 : Int) = (116364573392579529983641 : Int) * 1857900735931 * 1857900735931 := rfl
  have hBridge37 : (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) = N3.frac (116364573392579529983641) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082E2LogY ^ 2) = (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogY) := pow_two q11EdgeS001G022082E2LogY
  have hBridge39 : (q11EdgeS001G022082E2LogY ^ 2) = N3.frac (116364573392579529983641) (3451795144572951394436761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3451795144572951394436761 - (116364573392579529983641 : Int) * 1) * (3451795144572951394436761 : Int) = (3335430571180371864453120 : Int) * 1 * 3451795144572951394436761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2)) = N3.frac (3335430571180371864453120) (3451795144572951394436761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3142625193855096194824023745202114713515338545381677561540408102991079469054318394982701049976627405502656721381542532748519310627391651672220970617888124181291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3451795144572951394436761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3036683147847333119092269561774768106440824734540784099305227993566351295764584934164815941135609660445640026164167885368694004058332890843303231536325428510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3335430571180371864453120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * 3451795144572951394436761 * (3036683147847333119092269561774768106440824734540784099305227993566351295764584934164815941135609660445640026164167885368694004058332890843303231536325428510720 : Int) = (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * 3142625193855096194824023745202114713515338545381677561540408102991079469054318394982701049976627405502656721381542532748519310627391651672220970617888124181291 * (3335430571180371864453120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))) = N3.frac (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261) (3036683147847333119092269561774768106440824734540784099305227993566351295764584934164815941135609660445640026164167885368694004058332890843303231536325428510720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3036683147847333119092269561774768106440824734540784099305227993566351295764584934164815941135609660445640026164167885368694004058332890843303231536325428510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * (1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 : Int) = (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * 1 * 3036683147847333119092269561774768106440824734540784099305227993566351295764584934164815941135609660445640026164167885368694004058332890843303231536325428510720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2)))) = N3.frac (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261) (1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G022082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G022082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G022082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G022082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((189597277039 : Int) * 1099511627776 - (758389108155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G022082E2LogUp - q11EdgeS001G022082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (758389108155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (758389108155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (758389108155 : Int) = (1 : Int) * 1099511627776 * (758389108155 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082E2LogUp - q11EdgeS001G022082E2LogDown) / q11EdgeS001G022082E2LogDown) = N3.frac (1) (758389108155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10021054387896199293004489553856734751254721623984587527707252378768959276023130282743892605747511879470612086341754021716690213392498539782900664069873914085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1171714237282691939809011603823950087294211245964540442864366535581441020323360552885605799562056385994449117731971760843907858320693003896 : Int) * 1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 - (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * 3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915) * (10021054387896199293004489553856734751254721623984587527707252378768959276023130282743892605747511879470612086341754021716690213392498539782900664069873914085376 : Int) = (-3722068089132418843778154128446134366814988769997614232482089006915232175830446727303073895477383381966767688570291273763338749515060866360057209792218844843185 : Int) * 3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 * 1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) = N3.frac (-3722068089132418843778154128446134366814988769997614232482089006915232175830446727303073895477383381966767688570291273763338749515060866360057209792218844843185) (10021054387896199293004489553856734751254721623984587527707252378768959276023130282743892605747511879470612086341754021716690213392498539782900664069873914085376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10021054387896199293004489553856734751254721623984587527707252378768959276023130282743892605747511879470612086341754021716690213392498539782900664069873914085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3722068089132418843778154128446134366814988769997614232482089006915232175830446727303073895477383381966767688570291273763338749515060866360057209792218844843185 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 10021054387896199293004489553856734751254721623984587527707252378768959276023130282743892605747511879470612086341754021716690213392498539782900664069873914085376) * (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 : Int) = (-8399104728483513349989201195722496744485058074839804351816180866827729380586527986197168087321649659566871003475810585034118597495209715135172896151656478704067590364897358693 : Int) * 10021054387896199293004489553856734751254721623984587527707252378768959276023130282743892605747511879470612086341754021716690213392498539782900664069873914085376 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogK : Rat) * L2.hi)) = N3.frac (-8399104728483513349989201195722496744485058074839804351816180866827729380586527986197168087321649659566871003475810585034118597495209715135172896151656478704067590364897358693) (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1171714237282691939809011603823950087294211245964540442864366535581441020323360552885605799562056385994449117731971760843907858320693003896 : Int) * 1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 + (846905748797669269099803299173288976098475974979995219419770893005663977615247728678225517898080816089340226779763156438001273427759989901742653826261 : Int) * 3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915) * (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 : Int) = (-18610340389766314798244598881643654088637871427488656813730760552871281940778411113909019384624032728560504580955001401352325422667220285568126715446079071682699 : Int) * 3154647318462201514411810953539976273516488977142567511561662548717566582540712693122703066394314044659610842781837922315784521118377617915 * 1518341573923666559546134780887384053220412367270392049652613996783175647882292467082407970567804830222820013082083942684347002029166445421651615768162714255360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) = N3.frac (-18610340389766314798244598881643654088637871427488656813730760552871281940778411113909019384624032728560504580955001401352325422667220285568126715446079071682699) (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (758389108155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18610340389766314798244598881643654088637871427488656813730760552871281940778411113909019384624032728560504580955001401352325422667220285568126715446079071682699 : Int) * 758389108155 + (1 : Int) * 50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880) * (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 : Int) = (-18610340389700246771422092812229569087024029027069941891924391302169241230516748856109876518433432956959888984034722790350615749638373922247872772157279699697803 : Int) * 50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 * 758389108155 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogUp - q11EdgeS001G022082E2LogDown) / q11EdgeS001G022082E2LogDown)) = N3.frac (-18610340389700246771422092812229569087024029027069941891924391302169241230516748856109876518433432956959888984034722790350615749638373922247872772157279699697803) (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18610340389700246771422092812229569087024029027069941891924391302169241230516748856109876518433432956959888984034722790350615749638373922247872772157279699697803 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880) * (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 : Int) = (-8399104723146575689050090594880968353602474483525803590974944661855770693384784163699496716651930415973522654393416109358460932356931903153058087216706650564194943399803866267 : Int) * 50105271939480996465022447769283673756273608119922937638536261893844796380115651413719463028737559397353060431708770108583451066962492698914503320349369570426880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogUp - q11EdgeS001G022082E2LogDown) / q11EdgeS001G022082E2LogDown)) + ((q11EdgeS001G022082E2LogK : Rat) * L2.lo)) = N3.frac (-8399104723146575689050090594880968353602474483525803590974944661855770693384784163699496716651930415973522654393416109358460932356931903153058087216706650564194943399803866267) (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1932632652431 : Int) * 4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 ≤ (-8399104728483513349989201195722496744485058074839804351816180866827729380586527986197168087321649659566871003475810585034118597495209715135172896151656478704067590364897358693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3696665296914507105952131727709467892340324502564051225047192383506140025697890393266838766301694040269399366004223013161068558765939525004537833829561653565731332296626143232 rfl
  have hInt115 : (-8399104728483513349989201195722496744485058074839804351816180866827729380586527986197168087321649659566871003475810585034118597495209715135172896151656478704067590364897358693 : Int) * 1099511627776 < ((-1932632652431 : Int)+1) * 4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081745799608872836467153833783802386234963137046519457338849438340325693536161445962693764362517175451069196284897671327557069415755716820041721715231434434268667703373856767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogK : Rat) * L2.hi))) = N3.frac (-1932632652431) 1099511627776 := root129_rdn_cert (-1932632652431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1932632651202 : Int)-1) * 4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 < (-8399104723146575689050090594880968353602474483525803590974944661855770693384784163699496716651930415973522654393416109358460932356931903153058087216706650564194943399803866267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3832853684403407368035738693001047575932014352233352087810915756259605586449290553976959906884223841319830768856419276648162329402913135402758059786473863493463441632613367807 rfl
  have hInt119 : (-8399104723146575689050090594880968353602474483525803590974944661855770693384784163699496716651930415973522654393416109358460932356931903153058087216706650564194943399803866267 : Int) * 1099511627776 ≤ (-1932632651202 : Int) * 4778411096523379942419285561493270278575287639610570682386041821846465719234051839229532530664211215720468562289120684488625628181695241824579555544793088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945557412119972574383546868492222702643273287377218594575126065586860132784761285252572623779987374400637793432701407840463298778782106421821495758319224506536558367386632192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogUp - q11EdgeS001G022082E2LogDown) / q11EdgeS001G022082E2LogDown)) + ((q11EdgeS001G022082E2LogK : Rat) * L2.lo))) = N3.frac (-1932632651202) 1099511627776 := root129_rup_cert (-1932632651202 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082E2LogPositive.lo = N3.frac (-1932632652431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082E2LogPositive.hi = N3.frac (-966316325601) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1932632652431 : Int) * 1099511627776 = (-1932632652431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogK : Rat) * L2.hi))) = q11EdgeS001G022082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1932632651202 : Int) * 549755813888 = (-966316325601 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082E2LogY * q11EdgeS001G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E2LogY) * q11EdgeS001G022082E2LogP6) / ((1 : Rat) - (q11EdgeS001G022082E2LogY ^ 2))))) + ((q11EdgeS001G022082E2LogUp - q11EdgeS001G022082E2LogDown) / q11EdgeS001G022082E2LogDown)) + ((q11EdgeS001G022082E2LogK : Rat) * L2.lo))) = q11EdgeS001G022082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082E2LogValue : QI := ⟨((-1932632652431 : Rat) / 1099511627776), ((-966316325601 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082E2LogValue_exact : logI q11EdgeS001G022082E2LogArgument = q11EdgeS001G022082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082E2LogArgument q11EdgeS001G022082E2LogK q11EdgeS001G022082E2LogPositive q11EdgeS001G022082E2LogValue q11EdgeS001G022082E2LogK_exact q11EdgeS001G022082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E2LogArgument = N3.frac (16917221993937849602444906752275063291761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (16917221993937849602444906752275063291761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16917221993937849602444906752275063291760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082E2LogPositive.lo = N3.frac (-1932632652431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082E2LogPositive.hi = N3.frac (-966316325601) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G022082E2LogValue.lo = N3.frac (-1932632652431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082E2LogValue.hi = N3.frac (-966316325601) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1932632652431 : Int) * 1099511627776 = (-1932632652431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082E2LogPositive.lo = q11EdgeS001G022082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-966316325601 : Int) * 549755813888 = (-966316325601 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G022082E2LogPositive.hi = q11EdgeS001G022082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082E2AtanMagnitude : Rat := ((125453555137617494681 : Rat) / 34331144712500000000)
def q11EdgeS001G022082E2AtanReduced : Rat := ((34331144712500000000 : Rat) / 125453555137617494681)
def q11EdgeS001G022082E2AtanRatio : Rat := ((11871023712382505319 : Rat) / 536145365262969978724)
def q11EdgeS001G022082E2AtanDown : Rat := ((12172378473 : Rat) / 549755813888)
def q11EdgeS001G022082E2AtanUp : Rat := ((24344756947 : Rat) / 1099511627776)
def q11EdgeS001G022082E2AtanIndex : Nat := 1
theorem q11EdgeS001G022082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082E2AtanArgument = q11EdgeS001G022082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082E2AtanArgument = N3.frac (125453555137617494681) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (125453555137617494681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125453555137617494681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082E2AtanMagnitude = N3.frac (125453555137617494681) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125453555137617494681 : Int) * 34331144712500000000 = (125453555137617494681 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082E2AtanArgument = q11EdgeS001G022082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082E2AtanMagnitude = q11EdgeS001G022082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G022082E2AtanMagnitude = N3.frac (125453555137617494681) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (125453555137617494681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91122410425117494680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (125453555137617494681 : Int) = (34331144712500000000 : Int) * 1 * (125453555137617494681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082E2AtanMagnitude) = N3.frac (34331144712500000000) (125453555137617494681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082E2AtanReduced = N3.frac (34331144712500000000) (125453555137617494681) := rfl
  have hInt14 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 125453555137617494681 = (34331144712500000000 : Int) * 125453555137617494681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082E2AtanMagnitude) = q11EdgeS001G022082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082E2AtanIndex_exact : atIdx q11EdgeS001G022082E2AtanReduced = q11EdgeS001G022082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G022082E2AtanReduced = N3.frac (34331144712500000000) (125453555137617494681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125453555137617494681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125453555137617494680 rfl
  have hInt12 : (1 : Int) * 125453555137617494681 ≤ (34331144712500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149195602562382505319 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G022082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125453555137617494681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125453555137617494680 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (34331144712500000000 : Int) * 8 < (3 : Int) * 125453555137617494681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101711507712852484042 rfl
  have hBridge25 : q11EdgeS001G022082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G022082E2AtanIndex]
theorem q11EdgeS001G022082E2AtanRatio_exact : (q11EdgeS001G022082E2AtanReduced - (q11EdgeS001G022082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082E2AtanReduced * ((q11EdgeS001G022082E2AtanIndex : Rat) / 4)) = q11EdgeS001G022082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G022082E2AtanReduced = N3.frac (34331144712500000000) (125453555137617494681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G022082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G022082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G022082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501814220550469978724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 4 - (1 : Int) * 125453555137617494681) * (501814220550469978724 : Int) = (11871023712382505319 : Int) * 125453555137617494681 * 4 := rfl
  have hBridge16 : (q11EdgeS001G022082E2AtanReduced - ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11871023712382505319) (501814220550469978724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (1 : Int) * (125453555137617494681 : Int) = (8582786178125000000 : Int) * 125453555137617494681 * 4 := rfl
  have hBridge22 : (q11EdgeS001G022082E2AtanReduced * ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (8582786178125000000) (125453555137617494681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 125453555137617494681 + (8582786178125000000 : Int) * 1) * (125453555137617494681 : Int) = (134036341315742494681 : Int) * 1 * 125453555137617494681 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082E2AtanReduced * ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (134036341315742494681) (125453555137617494681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (501814220550469978724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125453555137617494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (536145365262969978724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134036341315742494681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11871023712382505319 : Int) * 125453555137617494681 * (536145365262969978724 : Int) = (11871023712382505319 : Int) * 501814220550469978724 * (134036341315742494681 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082E2AtanReduced - ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082E2AtanReduced * ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11871023712382505319) (536145365262969978724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082E2AtanRatio = N3.frac (11871023712382505319) (536145365262969978724) := rfl
  have hInt35 : (536145365262969978724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (536145365262969978724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11871023712382505319 : Int) * 536145365262969978724 = (11871023712382505319 : Int) * 536145365262969978724 := rfl
  have hBridge38 : ((q11EdgeS001G022082E2AtanReduced - ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082E2AtanReduced * ((q11EdgeS001G022082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082E2AtanDown_exact : rdn q11EdgeS001G022082E2AtanRatio = q11EdgeS001G022082E2AtanDown := by
  have hBridge1 : q11EdgeS001G022082E2AtanRatio = N3.frac (11871023712382505319) (536145365262969978724) := rfl
  have hInt2 : 0 < (536145365262969978724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24344756946 : Int) * 536145365262969978724 ≤ (11871023712382505319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317787364308096923640 rfl
  have hInt4 : (11871023712382505319 : Int) * 1099511627776 < ((24344756946 : Int)+1) * 536145365262969978724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218358000954873055083 rfl
  have hBridge5 : (rdn q11EdgeS001G022082E2AtanRatio) = N3.frac (24344756946) 1099511627776 := root129_rdn_cert (24344756946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24344756946 : Int) * 549755813888 = (12172378473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082E2AtanRatio) = q11EdgeS001G022082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082E2AtanUp_exact : rup q11EdgeS001G022082E2AtanRatio = q11EdgeS001G022082E2AtanUp := by
  have hBridge1 : q11EdgeS001G022082E2AtanRatio = N3.frac (11871023712382505319) (536145365262969978724) := rfl
  have hInt2 : 0 < (536145365262969978724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24344756947 : Int)-1) * 536145365262969978724 < (11871023712382505319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317787364308096923639 rfl
  have hInt4 : (11871023712382505319 : Int) * 1099511627776 ≤ (24344756947 : Int) * 536145365262969978724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218358000954873055084 rfl
  have hBridge5 : (rup q11EdgeS001G022082E2AtanRatio) = N3.frac (24344756947) 1099511627776 := root129_rup_cert (24344756947 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082E2AtanUp = N3.frac (24344756947) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24344756947 : Int) * 1099511627776 = (24344756947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082E2AtanRatio) = q11EdgeS001G022082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082E2AtanH0 : Rat := ((970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G022082E2AtanH1 : Rat := ((3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G022082E2AtanH2 : Rat := ((2124993781593656856572755634224415939627924175001027909950425273610959693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G022082E2AtanH3 : Rat := ((1004399405855880065094657724440491247382282452455 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G022082E2AtanH4 : Rat := ((3323212502761020646136423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G022082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082E2AtanP1 : Rat := ((148166797689953811729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082E2AtanP2 : Rat := ((21953399937695702199690186345376377969441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082E2AtanP3 : Rat := ((3252764967175203723018290148705047675060176905648639029373489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082E2AtanP4 : Rat := ((481951768824417661223182598218861836629101071113768517896793671342170530329852481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082E2AtanP5 : Rat := ((71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082E2AtanP6 : Rat := ((10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082E2AtanH6_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 6 0 = q11EdgeS001G022082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082E2AtanH5_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 5 1 = q11EdgeS001G022082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-148166797689953811729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH6)) = q11EdgeS001G022082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E2AtanDown ^ 2) 5 0 q11EdgeS001G022082E2AtanH6 q11EdgeS001G022082E2AtanH5 q11EdgeS001G022082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4873852b0d96e485 : q11EdgeS001G022082E2AtanH4 = N3.frac (3323212502761020646136423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanH4_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 4 2 = q11EdgeS001G022082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH4 = N3.frac (3323212502761020646136423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4873852b0d96e485
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-148166797689953811729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-148166797689953811729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH5) = N3.frac (-148166797689953811729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-148166797689953811729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323212502761020646136423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH5)) = N3.frac (3323212502761020646136423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323212502761020646136423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323212502761020646136423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH5)) = q11EdgeS001G022082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E2AtanDown ^ 2) 4 1 q11EdgeS001G022082E2AtanH5 q11EdgeS001G022082E2AtanH4 q11EdgeS001G022082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c85167318cc5564 : q11EdgeS001G022082E2AtanH3 = N3.frac (1004399405855880065094657724440491247382282452455) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanH3_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 3 3 = q11EdgeS001G022082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH3 = N3.frac (1004399405855880065094657724440491247382282452455) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c85167318cc5564
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E2AtanH4 = N3.frac (3323212502761020646136423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4873852b0d96e485
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-148166797689953811729 : Int) * (3323212502761020646136423 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-54709972730813024339371150279046947310167263 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH4) = N3.frac (-54709972730813024339371150279046947310167263) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-54709972730813024339371150279046947310167263 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004399405855880065094657724440491247382282452455 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH4)) = N3.frac (1004399405855880065094657724440491247382282452455) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004399405855880065094657724440491247382282452455 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004399405855880065094657724440491247382282452455 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH4)) = q11EdgeS001G022082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E2AtanDown ^ 2) 3 2 q11EdgeS001G022082E2AtanH4 q11EdgeS001G022082E2AtanH3 q11EdgeS001G022082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acb1c113a7942f9c : q11EdgeS001G022082E2AtanH2 = N3.frac (2124993781593656856572755634224415939627924175001027909950425273610959693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanH2_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 2 4 = q11EdgeS001G022082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH2 = N3.frac (2124993781593656856572755634224415939627924175001027909950425273610959693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_acb1c113a7942f9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E2AtanH3 = N3.frac (1004399405855880065094657724440491247382282452455) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c85167318cc5564
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-148166797689953811729 : Int) * (1004399405855880065094657724440491247382282452455 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-148818643567357991429834271381579945403477685490229807926437463844695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH3) = N3.frac (-148818643567357991429834271381579945403477685490229807926437463844695) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-148818643567357991429834271381579945403477685490229807926437463844695 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124993781593656856572755634224415939627924175001027909950425273610959693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH3)) = N3.frac (2124993781593656856572755634224415939627924175001027909950425273610959693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124993781593656856572755634224415939627924175001027909950425273610959693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124993781593656856572755634224415939627924175001027909950425273610959693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH3)) = q11EdgeS001G022082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E2AtanDown ^ 2) 2 3 q11EdgeS001G022082E2AtanH3 q11EdgeS001G022082E2AtanH2 q11EdgeS001G022082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23287cd8c049539c : q11EdgeS001G022082E2AtanH1 = N3.frac (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanH1_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 1 5 = q11EdgeS001G022082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH1 = N3.frac (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23287cd8c049539c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E2AtanH2 = N3.frac (2124993781593656856572755634224415939627924175001027909950425273610959693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_acb1c113a7942f9c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-148166797689953811729 : Int) * (2124993781593656856572755634224415939627924175001027909950425273610959693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-314853523729797251466439268187164286016811560913801203674705800542194606760372717015129639197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH2) = N3.frac (-314853523729797251466439268187164286016811560913801203674705800542194606760372717015129639197) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-314853523729797251466439268187164286016811560913801203674705800542194606760372717015129639197 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH2)) = N3.frac (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH2)) = q11EdgeS001G022082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E2AtanDown ^ 2) 1 4 q11EdgeS001G022082E2AtanH2 q11EdgeS001G022082E2AtanH1 q11EdgeS001G022082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35d00095ba7d3af9 : q11EdgeS001G022082E2AtanH0 = N3.frac (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanH0_exact : hsum (-q11EdgeS001G022082E2AtanDown ^ 2) 0 6 = q11EdgeS001G022082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge8 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (-148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E2AtanH0 = N3.frac (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35d00095ba7d3af9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E2AtanH1 = N3.frac (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23287cd8c049539c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-148166797689953811729 : Int) * (3211379692669241786847488794989491491993673163392693426192143925612258550654510334031924937139369 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-158606615076449865280665690506244811840690129428401040932149375696721680272364088969887615470571428961869786286619667 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH1) = N3.frac (-158606615076449865280665690506244811840690129428401040932149375696721680272364088969887615470571428961869786286619667) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-158606615076449865280665690506244811840690129428401040932149375696721680272364088969887615470571428961869786286619667 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH1)) = N3.frac (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082E2AtanDown ^ 2)) * q11EdgeS001G022082E2AtanH1)) = q11EdgeS001G022082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E2AtanDown ^ 2) 0 5 q11EdgeS001G022082E2AtanH1 q11EdgeS001G022082E2AtanH0 q11EdgeS001G022082E2AtanH1_exact hBridge33
theorem q11EdgeS001G022082E2AtanP0_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb6b0bffe05c4357 : q11EdgeS001G022082E2AtanP1 = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanP1_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP1 = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb6b0bffe05c4357
  have hBridge2 : q11EdgeS001G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge10 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (148166797689953811729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E2AtanP0 * (q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148166797689953811729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (148166797689953811729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E2AtanP0 * (q11EdgeS001G022082E2AtanDown ^ 2)) = q11EdgeS001G022082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2AtanDown ^ 2) 0 q11EdgeS001G022082E2AtanP0 q11EdgeS001G022082E2AtanP1 q11EdgeS001G022082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63b36a1ee0e0b508 : q11EdgeS001G022082E2AtanP2 = N3.frac (21953399937695702199690186345376377969441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanP2_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP2 = N3.frac (21953399937695702199690186345376377969441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63b36a1ee0e0b508
  have hBridge2 : q11EdgeS001G022082E2AtanP1 = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb6b0bffe05c4357
  have hBridge3 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge10 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148166797689953811729 : Int) * (148166797689953811729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (21953399937695702199690186345376377969441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E2AtanP1 * (q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (21953399937695702199690186345376377969441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21953399937695702199690186345376377969441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (21953399937695702199690186345376377969441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E2AtanP1 * (q11EdgeS001G022082E2AtanDown ^ 2)) = q11EdgeS001G022082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2AtanDown ^ 2) 1 q11EdgeS001G022082E2AtanP1 q11EdgeS001G022082E2AtanP2 q11EdgeS001G022082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aec8d30e4c4e47ba : q11EdgeS001G022082E2AtanP3 = N3.frac (3252764967175203723018290148705047675060176905648639029373489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanP3_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP3 = N3.frac (3252764967175203723018290148705047675060176905648639029373489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aec8d30e4c4e47ba
  have hBridge2 : q11EdgeS001G022082E2AtanP2 = N3.frac (21953399937695702199690186345376377969441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63b36a1ee0e0b508
  have hBridge3 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge10 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21953399937695702199690186345376377969441 : Int) * (148166797689953811729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3252764967175203723018290148705047675060176905648639029373489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E2AtanP2 * (q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (3252764967175203723018290148705047675060176905648639029373489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3252764967175203723018290148705047675060176905648639029373489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3252764967175203723018290148705047675060176905648639029373489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E2AtanP2 * (q11EdgeS001G022082E2AtanDown ^ 2)) = q11EdgeS001G022082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2AtanDown ^ 2) 2 q11EdgeS001G022082E2AtanP2 q11EdgeS001G022082E2AtanP3 q11EdgeS001G022082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b16307e0f4f72fa : q11EdgeS001G022082E2AtanP4 = N3.frac (481951768824417661223182598218861836629101071113768517896793671342170530329852481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanP4_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP4 = N3.frac (481951768824417661223182598218861836629101071113768517896793671342170530329852481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b16307e0f4f72fa
  have hBridge2 : q11EdgeS001G022082E2AtanP3 = N3.frac (3252764967175203723018290148705047675060176905648639029373489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aec8d30e4c4e47ba
  have hBridge3 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge10 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3252764967175203723018290148705047675060176905648639029373489 : Int) * (148166797689953811729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (481951768824417661223182598218861836629101071113768517896793671342170530329852481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E2AtanP3 * (q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (481951768824417661223182598218861836629101071113768517896793671342170530329852481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481951768824417661223182598218861836629101071113768517896793671342170530329852481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (481951768824417661223182598218861836629101071113768517896793671342170530329852481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E2AtanP3 * (q11EdgeS001G022082E2AtanDown ^ 2)) = q11EdgeS001G022082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2AtanDown ^ 2) 3 q11EdgeS001G022082E2AtanP3 q11EdgeS001G022082E2AtanP4 q11EdgeS001G022082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b1dd034c097638e : q11EdgeS001G022082E2AtanP5 = N3.frac (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanP5_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP5 = N3.frac (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b1dd034c097638e
  have hBridge2 : q11EdgeS001G022082E2AtanP4 = N3.frac (481951768824417661223182598218861836629101071113768517896793671342170530329852481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b16307e0f4f72fa
  have hBridge3 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge10 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481951768824417661223182598218861836629101071113768517896793671342170530329852481 : Int) * (148166797689953811729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E2AtanP4 * (q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E2AtanP4 * (q11EdgeS001G022082E2AtanDown ^ 2)) = q11EdgeS001G022082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2AtanDown ^ 2) 4 q11EdgeS001G022082E2AtanP4 q11EdgeS001G022082E2AtanP5 q11EdgeS001G022082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_60c7b5be1295b44a : q11EdgeS001G022082E2AtanP6 = N3.frac (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanP6_exact : (q11EdgeS001G022082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G022082E2AtanP6 = N3.frac (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_60c7b5be1295b44a
  have hBridge2 : q11EdgeS001G022082E2AtanP5 = N3.frac (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b1dd034c097638e
  have hBridge3 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12172378473 : Int) * (12172378473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (148166797689953811729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E2AtanDown ^ 2) = (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanDown) := pow_two q11EdgeS001G022082E2AtanDown
  have hBridge10 : (q11EdgeS001G022082E2AtanDown ^ 2) = N3.frac (148166797689953811729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71409250227722880223610862413868893540556833062454260317946379189291846276740224413688479944217549649 : Int) * (148166797689953811729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E2AtanP5 * (q11EdgeS001G022082E2AtanDown ^ 2)) = N3.frac (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E2AtanP5 * (q11EdgeS001G022082E2AtanDown ^ 2)) = q11EdgeS001G022082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E2AtanDown ^ 2) 5 q11EdgeS001G022082E2AtanP5 q11EdgeS001G022082E2AtanP6 q11EdgeS001G022082E2AtanP5_exact hBridge19
def q11EdgeS001G022082E2AtanSeries : QI := ⟨((46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383 : Rat) / (5005 * 2 ^ 507)), ((46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G022082E2AtanShifted : QI := ⟨((53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783 : Rat) / (477313995361328125 * 2 ^ 507)), ((53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS001G022082E2AtanPositive : QI := ⟨((260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159 : Rat) / (477313995361328125 * 2 ^ 507)), ((260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS001G022082E2AtanValue : QI := ⟨((1433411157677 : Rat) / 1099511627776), ((1433411157679 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b2b66c79b20a5537 : q11EdgeS001G022082E2AtanSeries.lo = N3.frac (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e53c143b28686eb5 : q11EdgeS001G022082E2AtanSeries.hi = N3.frac (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanSeries_exact : atser q11EdgeS001G022082E2AtanRatio = q11EdgeS001G022082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082E2AtanRatio q11EdgeS001G022082E2AtanDown q11EdgeS001G022082E2AtanUp q11EdgeS001G022082E2AtanH0 q11EdgeS001G022082E2AtanP6 q11EdgeS001G022082E2AtanSeries
    q11EdgeS001G022082E2AtanDown_exact q11EdgeS001G022082E2AtanUp_exact q11EdgeS001G022082E2AtanH0_exact q11EdgeS001G022082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E2AtanDown = N3.frac (12172378473) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082E2AtanUp = N3.frac (24344756947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082E2AtanH0 = N3.frac (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35d00095ba7d3af9
  have hBridge7 : q11EdgeS001G022082E2AtanP6 = N3.frac (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_60c7b5be1295b44a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12172378473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12172378473 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12172378473 : Int) * (970706826064083517925274882377032399345324085494840204857313800104917862769418905376277632904893749960513443894873326573 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (11815810873176605532067725600853796247414562191485804462180076537002927334207642846521425823642925138371598444493049355439084063029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanH0) = N3.frac (11815810873176605532067725600853796247414562191485804462180076537002927334207642846521425823642925138371598444493049355439084063029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12172378473 : Int) * (10580479931682304153674427736457468720296116603698442134911365844307161348126884811294259456096683904569671925743856033121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) = N3.frac (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) / (13 : Rat)) = N3.frac (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11815810873176605532067725600853796247414562191485804462180076537002927334207642846521425823642925138371598444493049355439084063029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanH0) - ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) / (13 : Rat))) = N3.frac (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11815810873176605532067725600853796247414562191485804462180076537002927334207642846521425823642925138371598444493049355439084063029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (128789606154418189755225088029849009531003307932356789226631271366271960393677351549548911071867963766669460877596967689573235404233 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (46424426243866043944918621377471322548522146603682865420143893843947823428299696431121929464480342145584052743596919862920658811278725397709779410484222793 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanH0) + ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) / (13 : Rat))) = N3.frac (46424426243866043944918621377471322548522146603682865420143893843947823428299696431121929464480342145584052743596919862920658811278725397709779410484222793) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24344756947 : Int) * 549755813888 - (12172378473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082E2AtanUp - q11EdgeS001G022082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((46424426243866043944918621377471322548522146603682865420143893843947823428299696431121929464480342145584052743596919862920658811278725397709779410484222793 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanH0) + ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G022082E2AtanUp - q11EdgeS001G022082E2AtanDown)) = N3.frac (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082E2AtanSeries.lo = N3.frac (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2b66c79b20a5537
  have hBridge52 : q11EdgeS001G022082E2AtanSeries.hi = N3.frac (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e53c143b28686eb5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanH0) - ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) / (13 : Rat))) = q11EdgeS001G022082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanH0) + ((q11EdgeS001G022082E2AtanDown * q11EdgeS001G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G022082E2AtanUp - q11EdgeS001G022082E2AtanDown)) = q11EdgeS001G022082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c45542313fede4d : q11EdgeS001G022082E2AtanShifted.lo = N3.frac (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ba5cea70b068c39 : q11EdgeS001G022082E2AtanShifted.hi = N3.frac (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanShifted_exact : atanS q11EdgeS001G022082E2AtanReduced = q11EdgeS001G022082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082E2AtanReduced q11EdgeS001G022082E2AtanRatio q11EdgeS001G022082E2AtanIndex q11EdgeS001G022082E2AtanSeries q11EdgeS001G022082E2AtanShifted
    q11EdgeS001G022082E2AtanIndex_exact q11EdgeS001G022082E2AtanRatio_exact q11EdgeS001G022082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G022082E2AtanSeries.lo = N3.frac (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2b66c79b20a5537
  have hBridge9 : q11EdgeS001G022082E2AtanSeries.hi = N3.frac (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e53c143b28686eb5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (46424426243866043944819453380732420542410623285899881682805021296839908700595190352169900054977210584890900082071581530820323326402975732588808019222963383 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G022082E2AtanSeries.lo) = N3.frac (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (46424426245773313414441514580360103570875027140825411038312617062948077405707531581609347302456676623835124193261828772864828751170292428749188329912687433 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G022082E2AtanSeries.hi) = N3.frac (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G022082E2AtanShifted.lo = N3.frac (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c45542313fede4d
  have hBridge21 : q11EdgeS001G022082E2AtanShifted.hi = N3.frac (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ba5cea70b068c39
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G022082E2AtanSeries.lo) = q11EdgeS001G022082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G022082E2AtanSeries.hi) = q11EdgeS001G022082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G022082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b3d48ffaf5d34db : q11EdgeS001G022082E2AtanPositive.lo = N3.frac (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_140280cd99147bdb : q11EdgeS001G022082E2AtanPositive.hi = N3.frac (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E2AtanPositive_exact : atanP q11EdgeS001G022082E2AtanMagnitude = q11EdgeS001G022082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082E2AtanMagnitude q11EdgeS001G022082E2AtanReduced q11EdgeS001G022082E2AtanShifted q11EdgeS001G022082E2AtanPositive
    q11EdgeS001G022082E2AtanReduced_exact q11EdgeS001G022082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E2AtanMagnitude = N3.frac (125453555137617494681) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (125453555137617494681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91122410425117494680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082E2AtanShifted.lo = N3.frac (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c45542313fede4d
  have hBridge24 : q11EdgeS001G022082E2AtanShifted.hi = N3.frac (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ba5cea70b068c39
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (53421077385160232003479101900110750689588949801890394647098546985550495887493416930194618607110108156620867478587098302130786386933496594140866991537038240401230983757561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082E2AtanShifted.hi) = N3.frac (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (53421077384978340612314685480345959994048054001330702684164078250154852008691928741112123722796825432943703361242663399890148272442388952544733740617997933698486616555783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082E2AtanShifted.lo) = N3.frac (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082E2AtanPositive.lo = N3.frac (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b3d48ffaf5d34db
  have hBridge46 : q11EdgeS001G022082E2AtanPositive.hi = N3.frac (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_140280cd99147bdb
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082E2AtanShifted.hi) = q11EdgeS001G022082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082E2AtanShifted.lo) = q11EdgeS001G022082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082E2AtanValue_exact : atanI q11EdgeS001G022082E2AtanArgument = q11EdgeS001G022082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082E2AtanArgument q11EdgeS001G022082E2AtanMagnitude q11EdgeS001G022082E2AtanPositive q11EdgeS001G022082E2AtanValue
    q11EdgeS001G022082E2AtanMagnitude_exact q11EdgeS001G022082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E2AtanArgument = N3.frac (125453555137617494681) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (125453555137617494681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125453555137617494681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082E2AtanPositive.lo = N3.frac (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b3d48ffaf5d34db
  have hBridge10 : q11EdgeS001G022082E2AtanPositive.hi = N3.frac (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_140280cd99147bdb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1433411157677 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142188631148458380519612461861157893957549630070302889672962274362431561411338464745894721125665554002712461556478377983844631660927410818031784490250372440225656428560384 rfl
  have hInt13 : (260725148993698504568419886650580960152010345091934564091613778408772110912971829009049711195676992422354241380975796316063511782821984300595241026836102820572685570769159 : Int) * 1099511627776 < ((1433411157677 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 57803067978985345791618183068311512253928561341385822135678757099008253664410999941492569060993995637670690958883415905329347452990513891830389345013627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS001G022082E2AtanPositive.lo) = N3.frac (1433411157677) 1099511627776 := root129_rdn_cert (1433411157677 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1433411157679 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142188632698109289199587385589299286177536938355709312407917665830243752708078018509966319695332691391545764383751804248195443658831821211596883942496971359772639003410431 rfl
  have hInt17 : (260725148993880395960584261565982969479107394117141603085605638101226198350816522355439405155369022469468341949253528966506065659889900911637244173324732750824740807147257 : Int) * 1099511627776 ≤ (1433411157679 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 57803066429334437111643259340170120033941253055979399400723365631196062367671446177420970491326858248837388131609989640978535455086103498265289892767028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS001G022082E2AtanPositive.hi) = N3.frac (1433411157679) 1099511627776 := root129_rup_cert (1433411157679 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082E2AtanValue.lo = N3.frac (1433411157677) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082E2AtanValue.hi = N3.frac (1433411157679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1433411157677 : Int) * 1099511627776 = (1433411157677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082E2AtanPositive.lo) = q11EdgeS001G022082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1433411157679 : Int) * 1099511627776 = (1433411157679 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082E2AtanPositive.hi) = q11EdgeS001G022082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082E2 : EV := ⟨⟨((-335156351671 : Rat) / 549755813888), ((-670312703095 : Rat) / 1099511627776)⟩, ⟨((-1932632652431 : Rat) / 2199023255552), ((-966316325601 : Rat) / 1099511627776)⟩, ⟨((1433411157677 : Rat) / 1099511627776), ((1433411157679 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082E2AtU_exact : edge q11EdgeS001G022082E2U q11EdgeS001G022082Y = q11EdgeS001G022082E2 := by
  refine q11Edge082_exact q11EdgeS001G022082E2U q11EdgeS001G022082Y q11EdgeS001G022082E2LogArgument q11EdgeS001G022082E2AtanArgument q11EdgeS001G022082E2LogValue q11EdgeS001G022082E2AtanValue q11EdgeS001G022082E2
    q11EdgeS001G022082E2LogArgument_exact q11EdgeS001G022082E2AtanArgument_exact q11EdgeS001G022082E2LogValue_exact q11EdgeS001G022082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E2U = N3.frac (125453555137617494681) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (125453555137617494681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125453555137617494681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082E2LogValue.lo = N3.frac (-1932632652431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082E2LogValue.hi = N3.frac (-966316325601) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1932632652431 : Int) * (2199023255552 : Int) = (-1932632652431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) = N3.frac (-1932632652431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-966316325601 : Int) * (1099511627776 : Int) = (-966316325601 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) = N3.frac (-966316325601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082E2AtanValue.lo = N3.frac (1433411157677) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082E2AtanValue.hi = N3.frac (1433411157679) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1932632652431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4131655907983 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4131655907983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125453555137617494681 : Int) * (-4131655907983 : Int) * (688776326385117682757732925440000 : Int) = (-518330922261808364505572727938423 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) - (1 : Rat))) = N3.frac (-518330922261808364505572727938423) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1433411157677 : Int) * (2152426019953492758617915392 : Int) = (307566536792007764580390625 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.lo) = N3.frac (307566536792007764580390625) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-518330922261808364505572727938423 : Int) * 2152426019953492758617915392 + (307566536792007764580390625 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-419909630488365879839847727938423 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.lo)) = N3.frac (-419909630488365879839847727938423) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-966316325601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2065827953377 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2065827953377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (125453555137617494681 : Int) * (-2065827953377 : Int) * (344388163192558841378866462720000 : Int) = (-259165461053812972620720413487737 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) - (1 : Rat))) = N3.frac (-259165461053812972620720413487737) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1433411157679 : Int) * (2152426019953492758617915392 : Int) = (307566536792436903889296875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.hi) = N3.frac (307566536792436903889296875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-259165461053812972620720413487737 : Int) * 2152426019953492758617915392 + (307566536792436903889296875 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-209954815167023067998432913487737 : Int) * 344388163192558841378866462720000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.hi)) = N3.frac (-209954815167023067998432913487737) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-670312703342 : Int) * 688776326385117682757732925440000 ≤ (-419909630488365879839847727938423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98110153173301373377859396042752 rfl
  have hInt80 : (-419909630488365879839847727938423 : Int) * 1099511627776 < ((-670312703342 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590666173211816309379873529397247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.lo))) = N3.frac (-670312703342) 1099511627776 := root129_rdn_cert (-670312703342 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-670312703095 : Int)-1) * 344388163192558841378866462720000 < (-209954815167023067998432913487737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167743306603367548227218296537087 rfl
  have hInt84 : (-209954815167023067998432913487737 : Int) * 1099511627776 ≤ (-670312703095 : Int) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176644856589191293151648166182912 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.hi))) = N3.frac (-670312703095) 1099511627776 := root129_rup_cert (-670312703095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082E2.g.lo = N3.frac (-335156351671) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-670312703342 : Int) * 549755813888 = (-335156351671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.lo))) = q11EdgeS001G022082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082E2.g.hi = N3.frac (-670312703095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-670312703095 : Int) * 1099511627776 = (-670312703095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E2AtanValue.hi))) = q11EdgeS001G022082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082E2.l.lo = N3.frac (-1932632652431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1932632652431 : Int) * 2199023255552 = (-1932632652431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.lo) = q11EdgeS001G022082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082E2.l.hi = N3.frac (-966316325601) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-966316325601 : Int) * 1099511627776 = (-966316325601 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E2LogValue.hi) = q11EdgeS001G022082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082E2.a.lo = N3.frac (1433411157677) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1433411157677 : Int) * 1099511627776 = (1433411157677 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082E2AtanValue.lo = q11EdgeS001G022082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082E2.a.hi = N3.frac (1433411157679) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1433411157679 : Int) * 1099511627776 = (1433411157679 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082E2AtanValue.hi = q11EdgeS001G022082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082E2_exact : edge (q11EdgeS001G022082X - 2) q11EdgeS001G022082Y = q11EdgeS001G022082E2 := by
  rw [q11EdgeS001G022082E2U_exact]
  exact q11EdgeS001G022082E2AtU_exact

end Li2Lean.P0.Q11Data
end
