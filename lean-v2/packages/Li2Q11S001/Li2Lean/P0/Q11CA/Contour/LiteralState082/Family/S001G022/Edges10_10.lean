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
def q11EdgeS001G022082F01U : Rat := ((1221720789356917452181 : Rat) / 313219209776942845000)
def q11EdgeS001G022082F01LogArgument : Rat := ((1493780314644160080407928499289376421656761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082F01AtanArgument : Rat := ((1221720789356917452181 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082F01U_exact : q11EdgeS001G022082X + frequencyEdge 1 = q11EdgeS001G022082F01U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 2 + (3 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (1221720789356917452181 : Int) * 313219209776942845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G022082X + frequencyEdge 1) = N3.frac (1221720789356917452181) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082F01U = N3.frac (1221720789356917452181) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221720789356917452181 : Int) * 313219209776942845000 = (1221720789356917452181 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X + frequencyEdge 1) = q11EdgeS001G022082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082F01LogArgument_exact : q11EdgeS001G022082F01U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082F01LogArgument := by
  have hBridge1 : q11EdgeS001G022082F01U = N3.frac (1221720789356917452181) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221720789356917452181 : Int) * (1221720789356917452181 : Int) * (98106273373292528301859394396694025000000 : Int) = (1492601687146889463700272249289376421656761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082F01U * q11EdgeS001G022082F01U) = N3.frac (1492601687146889463700272249289376421656761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01U ^ 2) = (q11EdgeS001G022082F01U * q11EdgeS001G022082F01U) := pow_two q11EdgeS001G022082F01U
  have hBridge8 : (q11EdgeS001G022082F01U ^ 2) = N3.frac (1492601687146889463700272249289376421656761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1492601687146889463700272249289376421656761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (1493780314644160080407928499289376421656761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082F01U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (1493780314644160080407928499289376421656761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082F01LogArgument = N3.frac (1493780314644160080407928499289376421656761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1493780314644160080407928499289376421656761 : Int) * 98106273373292528301859394396694025000000 = (1493780314644160080407928499289376421656761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082F01U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082F01AtanArgument_exact : q11EdgeS001G022082F01U / q11EdgeS001G022082Y = q11EdgeS001G022082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G022082F01U = N3.frac (1221720789356917452181) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221720789356917452181 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (1221720789356917452181 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082F01U / q11EdgeS001G022082Y) = N3.frac (1221720789356917452181) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082F01AtanArgument = N3.frac (1221720789356917452181) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221720789356917452181 : Int) * 34331144712500000000 = (1221720789356917452181 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082F01U / q11EdgeS001G022082Y) = q11EdgeS001G022082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082F01LogK : Int := 4
def q11EdgeS001G022082F01LogDown : Rat := ((523166348345 : Rat) / 549755813888)
def q11EdgeS001G022082F01LogUp : Rat := ((1046332696691 : Rat) / 1099511627776)
def q11EdgeS001G022082F01LogY : Rat := ((-26589465543 : Rat) / 1072922162233)
theorem q11EdgeS001G022082F01LogK_exact : logRed q11EdgeS001G022082F01LogArgument = q11EdgeS001G022082F01LogK := by
  have hBridge1 : q11EdgeS001G022082F01LogArgument = N3.frac (1493780314644160080407928499289376421656761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (673380946712695592896468518659545424841 : Int) * 1493780314644160080407928499289376421656761 + (-10252995734824276881888937786827908737793 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082F01LogArgument.num = (1493780314644160080407928499289376421656761 : Int) ∧ q11EdgeS001G022082F01LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (673380946712695592896468518659545424841) (-10252995734824276881888937786827908737793) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1493780314644160080407928499289376421656761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1493780314644160080407928499289376421656761 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1493780314644160080407928499289376421656761 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1569700373972680452829750310347104400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1493780314644160080407928499289376421656761 : Int) * 1 * (1569700373972680452829750310347104400000000 : Int) = (1493780314644160080407928499289376421656761 : Int) * 98106273373292528301859394396694025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082F01LogArgument / pow2z (4 : Int)) = N3.frac (1493780314644160080407928499289376421656761) (1569700373972680452829750310347104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1569700373972680452829750310347104400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569700373972680452829750310347104399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1493780314644160080407928499289376421656761 : Int) * 3 ≤ (4 : Int) * 1569700373972680452829750310347104400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1797460551958241570095215743520288335029717 rfl
  have hBridge42 : (q11EdgeS001G022082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1569700373972680452829750310347104400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569700373972680452829750310347104399999999 rfl
  have hInt45 : (2 : Int) * 1569700373972680452829750310347104400000000 ≤ (1493780314644160080407928499289376421656761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341940195987119335564284877173920464970283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G022082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1493780314644160080407928499289376421656761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G022082F01LogDown_exact : rdn (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK) = q11EdgeS001G022082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogArgument = N3.frac (1493780314644160080407928499289376421656761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569700373972680452829750310347104400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1493780314644160080407928499289376421656761 : Int) * 1 * (1569700373972680452829750310347104400000000 : Int) = (1493780314644160080407928499289376421656761 : Int) * 98106273373292528301859394396694025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK) = N3.frac (1493780314644160080407928499289376421656761) (1569700373972680452829750310347104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1569700373972680452829750310347104400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046332696690 : Int) * 1569700373972680452829750310347104400000000 ≤ (1493780314644160080407928499289376421656761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9673624637526665032971854854989865793536 rfl
  have hInt18 : (1493780314644160080407928499289376421656761 : Int) * 1099511627776 < ((1046332696690 : Int)+1) * 1569700373972680452829750310347104400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560026749335153787796778455492114534206463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK)) = N3.frac (1046332696690) 1099511627776 := root129_rdn_cert (1046332696690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F01LogDown = N3.frac (523166348345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046332696690 : Int) * 549755813888 = (523166348345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK)) = q11EdgeS001G022082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F01LogUp_exact : rup (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK) = q11EdgeS001G022082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G022082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogArgument = N3.frac (1493780314644160080407928499289376421656761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569700373972680452829750310347104400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1493780314644160080407928499289376421656761 : Int) * 1 * (1569700373972680452829750310347104400000000 : Int) = (1493780314644160080407928499289376421656761 : Int) * 98106273373292528301859394396694025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK) = N3.frac (1493780314644160080407928499289376421656761) (1569700373972680452829750310347104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1569700373972680452829750310347104400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046332696691 : Int)-1) * 1569700373972680452829750310347104400000000 < (1493780314644160080407928499289376421656761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9673624637526665032971854854989865793535 rfl
  have hInt18 : (1493780314644160080407928499289376421656761 : Int) * 1099511627776 ≤ (1046332696691 : Int) * 1569700373972680452829750310347104400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1560026749335153787796778455492114534206464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK)) = N3.frac (1046332696691) 1099511627776 := root129_rup_cert (1046332696691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F01LogUp = N3.frac (1046332696691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046332696691 : Int) * 1099511627776 = (1046332696691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082F01LogArgument / pow2z q11EdgeS001G022082F01LogK)) = q11EdgeS001G022082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F01LogY_exact : logCoordinate q11EdgeS001G022082F01LogDown = q11EdgeS001G022082F01LogY := by
  have hBridge1 : q11EdgeS001G022082F01LogDown = N3.frac (523166348345) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523166348345 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26589465543 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082F01LogDown - (1 : Rat)) = N3.frac (-26589465543) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523166348345 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072922162233 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082F01LogDown + (1 : Rat)) = N3.frac (1072922162233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26589465543 : Int) * 549755813888 * (1072922162233 : Int) = (-26589465543 : Int) * 549755813888 * (1072922162233 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082F01LogDown - (1 : Rat)) / (q11EdgeS001G022082F01LogDown + (1 : Rat))) = N3.frac (-26589465543) (1072922162233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082F01LogDown = ((q11EdgeS001G022082F01LogDown - (1 : Rat)) / (q11EdgeS001G022082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082F01LogDown = N3.frac (-26589465543) (1072922162233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt23 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26589465543 : Int) * 1072922162233 = (-26589465543 : Int) * 1072922162233 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082F01LogDown = q11EdgeS001G022082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082F01LogH0 : Rat := ((778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628 : Rat) / 778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865)
def q11EdgeS001G022082F01LogH1 : Rat := ((676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561 : Rat) / 2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355)
def q11EdgeS001G022082F01LogH2 : Rat := ((117514265554261113252711855565189992963327247770327167755851822145715866208 : Rat) / 587313557823619552165255784065256971212882557930522693084464405754466194065)
def q11EdgeS001G022082F01LogH3 : Rat := ((14583879215638815184970552310087169591575595878871 : Rat) / 102038388178662907253490043234776787180668564707117)
def q11EdgeS001G022082F01LogH4 : Rat := ((12669144625418857145572820 : Rat) / 113965034654862861183082611)
def q11EdgeS001G022082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F01LogP1 : Rat := ((706999677862384284849 : Rat) / 1151161966210735971546289)
def q11EdgeS001G022082F01LogP2 : Rat := ((499848544497515151419944642300521170952801 : Rat) / 1325173872450167626668701860191906327021669671521)
def q11EdgeS001G022082F01LogP3 : Rat := ((353392759939724868935810111379179912020796153397392362318412049 : Rat) / 1525489760580830005624040997572096029124370280339019982037569885076535569)
def q11EdgeS001G022082F01LogP4 : Rat := ((249848567436284384357919049921443080911788403230959881964604603875326643502169745601 : Rat) / 1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441)
def q11EdgeS001G022082F01LogP5 : Rat := ((176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249 : Rat) / 2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449)
def q11EdgeS001G022082F01LogP6 : Rat := ((124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401 : Rat) / 2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761)
theorem q11EdgeS001G022082F01LogH6_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 6 0 = q11EdgeS001G022082F01LogH6 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082F01LogH5_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 5 1 = q11EdgeS001G022082F01LogH5 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (706999677862384284849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1151161966210735971546289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH6)) = q11EdgeS001G022082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 5 0 q11EdgeS001G022082F01LogH6 q11EdgeS001G022082F01LogH5 q11EdgeS001G022082F01LogH6_exact hBridge32
theorem q11EdgeS001G022082F01LogH4_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 4 2 = q11EdgeS001G022082F01LogH4 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH4 = N3.frac (12669144625418857145572820) (113965034654862861183082611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12662781628318095687009179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (706999677862384284849 : Int) * (1 : Int) * (12662781628318095687009179 : Int) = (706999677862384284849 : Int) * 1151161966210735971546289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH5) = N3.frac (706999677862384284849) (12662781628318095687009179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12662781628318095687009179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113965034654862861183082611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12662781628318095687009179 + (706999677862384284849 : Int) * 9) * (113965034654862861183082611 : Int) = (12669144625418857145572820 : Int) * 9 * 12662781628318095687009179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH5)) = N3.frac (12669144625418857145572820) (113965034654862861183082611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113965034654862861183082611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113965034654862861183082611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12669144625418857145572820 : Int) * 113965034654862861183082611 = (12669144625418857145572820 : Int) * 113965034654862861183082611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH5)) = q11EdgeS001G022082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 4 1 q11EdgeS001G022082F01LogH5 q11EdgeS001G022082F01LogH4 q11EdgeS001G022082F01LogH5_exact hBridge32
theorem q11EdgeS001G022082F01LogH3_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 3 3 = q11EdgeS001G022082F01LogH3 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH3 = N3.frac (14583879215638815184970552310087169591575595878871) (102038388178662907253490043234776787180668564707117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F01LogH4 = N3.frac (12669144625418857145572820) (113965034654862861183082611) := rfl
  have hInt19 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113965034654862861183082611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14576912596951843893355720462110969597238366386731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (706999677862384284849 : Int) * (12669144625418857145572820 : Int) * (14576912596951843893355720462110969597238366386731 : Int) = (995231240995898802118835425171427762461356020 : Int) * 1151161966210735971546289 * 113965034654862861183082611 := rfl
  have hBridge23 : ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH4) = N3.frac (995231240995898802118835425171427762461356020) (14576912596951843893355720462110969597238366386731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14576912596951843893355720462110969597238366386731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102038388178662907253490043234776787180668564707117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14576912596951843893355720462110969597238366386731 + (995231240995898802118835425171427762461356020 : Int) * 7) * (102038388178662907253490043234776787180668564707117 : Int) = (14583879215638815184970552310087169591575595878871 : Int) * 7 * 14576912596951843893355720462110969597238366386731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH4)) = N3.frac (14583879215638815184970552310087169591575595878871) (102038388178662907253490043234776787180668564707117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102038388178662907253490043234776787180668564707117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102038388178662907253490043234776787180668564707117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14583879215638815184970552310087169591575595878871 : Int) * 102038388178662907253490043234776787180668564707117 = (14583879215638815184970552310087169591575595878871 : Int) * 102038388178662907253490043234776787180668564707117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH4)) = q11EdgeS001G022082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 3 2 q11EdgeS001G022082F01LogH4 q11EdgeS001G022082F01LogH3 q11EdgeS001G022082F01LogH4_exact hBridge32
theorem q11EdgeS001G022082F01LogH2_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 2 4 = q11EdgeS001G022082F01LogH2 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH2 = N3.frac (117514265554261113252711855565189992963327247770327167755851822145715866208) (587313557823619552165255784065256971212882557930522693084464405754466194065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F01LogH3 = N3.frac (14583879215638815184970552310087169591575595878871) (102038388178662907253490043234776787180668564707117) := rfl
  have hInt19 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102038388178662907253490043234776787180668564707117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117462711564723910433051156813051394242576511586104538616892881150893238813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (706999677862384284849 : Int) * (14583879215638815184970552310087169591575595878871 : Int) * (117462711564723910433051156813051394242576511586104538616892881150893238813 : Int) = (10310797907440563932139750427719744150147236844525827791788198964525479 : Int) * 1151161966210735971546289 * 102038388178662907253490043234776787180668564707117 := rfl
  have hBridge23 : ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH3) = N3.frac (10310797907440563932139750427719744150147236844525827791788198964525479) (117462711564723910433051156813051394242576511586104538616892881150893238813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117462711564723910433051156813051394242576511586104538616892881150893238813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587313557823619552165255784065256971212882557930522693084464405754466194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117462711564723910433051156813051394242576511586104538616892881150893238813 + (10310797907440563932139750427719744150147236844525827791788198964525479 : Int) * 5) * (587313557823619552165255784065256971212882557930522693084464405754466194065 : Int) = (117514265554261113252711855565189992963327247770327167755851822145715866208 : Int) * 5 * 117462711564723910433051156813051394242576511586104538616892881150893238813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH3)) = N3.frac (117514265554261113252711855565189992963327247770327167755851822145715866208) (587313557823619552165255784065256971212882557930522693084464405754466194065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587313557823619552165255784065256971212882557930522693084464405754466194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587313557823619552165255784065256971212882557930522693084464405754466194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117514265554261113252711855565189992963327247770327167755851822145715866208 : Int) * 587313557823619552165255784065256971212882557930522693084464405754466194065 = (117514265554261113252711855565189992963327247770327167755851822145715866208 : Int) * 587313557823619552165255784065256971212882557930522693084464405754466194065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH3)) = q11EdgeS001G022082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 2 3 q11EdgeS001G022082F01LogH3 q11EdgeS001G022082F01LogH2 q11EdgeS001G022082F01LogH3_exact hBridge32
theorem q11EdgeS001G022082F01LogH1_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 1 5 = q11EdgeS001G022082F01LogH1 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH1 = N3.frac (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561) (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F01LogH2 = N3.frac (117514265554261113252711855565189992963327247770327167755851822145715866208) (587313557823619552165255784065256971212882557930522693084464405754466194065) := rfl
  have hInt19 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587313557823619552165255784065256971212882557930522693084464405754466194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (676093030006460658116863454527470318927790962128700413880093499339329920284427328538163794804574785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (706999677862384284849 : Int) * (117514265554261113252711855565189992963327247770327167755851822145715866208 : Int) * (676093030006460658116863454527470318927790962128700413880093499339329920284427328538163794804574785 : Int) = (83082547891097288902894646015710487240154789799410588639681077484768490218777932764938645482592 : Int) * 1151161966210735971546289 * 587313557823619552165255784065256971212882557930522693084464405754466194065 := rfl
  have hBridge23 : ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH2) = N3.frac (83082547891097288902894646015710487240154789799410588639681077484768490218777932764938645482592) (676093030006460658116863454527470318927790962128700413880093499339329920284427328538163794804574785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (676093030006460658116863454527470318927790962128700413880093499339329920284427328538163794804574785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 676093030006460658116863454527470318927790962128700413880093499339329920284427328538163794804574785 + (83082547891097288902894646015710487240154789799410588639681077484768490218777932764938645482592 : Int) * 3) * (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 : Int) = (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561 : Int) * 3 * 676093030006460658116863454527470318927790962128700413880093499339329920284427328538163794804574785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH2)) = N3.frac (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561) (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561 : Int) * 2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 = (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561 : Int) * 2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH2)) = q11EdgeS001G022082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 1 4 q11EdgeS001G022082F01LogH2 q11EdgeS001G022082F01LogH1 q11EdgeS001G022082F01LogH2_exact hBridge32
theorem q11EdgeS001G022082F01LogH0_exact : hsum (q11EdgeS001G022082F01LogY ^ 2) 0 6 = q11EdgeS001G022082F01LogH0 := by
  have hBridge1 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt2 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge6 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge8 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F01LogH0 = N3.frac (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628) (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F01LogH1 = N3.frac (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561) (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355) := rfl
  have hInt19 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (706999677862384284849 : Int) * (676342277650133949983572138465517450389511426498098645646012542571784225755083662336458610741022561 : Int) * (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) = (159391257474451991023191406628986168997411657807617877205648317639964063685597179051196764762654112239965869404986492763 : Int) * 1151161966210735971546289 * 2028279090019381974350590363582410956783372886386101241640280498017989760853281985614491384413724355 := rfl
  have hBridge23 : ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH1) = N3.frac (159391257474451991023191406628986168997411657807617877205648317639964063685597179051196764762654112239965869404986492763) (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 + (159391257474451991023191406628986168997411657807617877205648317639964063685597179051196764762654112239965869404986492763 : Int) * 1) * (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) = (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628 : Int) * 1 * 778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH1)) = N3.frac (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628) (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628 : Int) * 778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 = (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628 : Int) * 778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F01LogY ^ 2) * q11EdgeS001G022082F01LogH1)) = q11EdgeS001G022082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 0 5 q11EdgeS001G022082F01LogH1 q11EdgeS001G022082F01LogH0 q11EdgeS001G022082F01LogH1_exact hBridge32
theorem q11EdgeS001G022082F01LogP0_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F01LogP0 := by
  have hBridge1 : q11EdgeS001G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082F01LogP1_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F01LogP1 := by
  have hBridge1 : q11EdgeS001G022082F01LogP1 = N3.frac (706999677862384284849) (1151161966210735971546289) := rfl
  have hBridge2 : q11EdgeS001G022082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt4 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge8 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge10 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (706999677862384284849 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1 * 1151161966210735971546289 := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogP0 * (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706999677862384284849 : Int) * 1151161966210735971546289 = (706999677862384284849 : Int) * 1151161966210735971546289 := rfl
  have hBridge19 : (q11EdgeS001G022082F01LogP0 * (q11EdgeS001G022082F01LogY ^ 2)) = q11EdgeS001G022082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 0 q11EdgeS001G022082F01LogP0 q11EdgeS001G022082F01LogP1 q11EdgeS001G022082F01LogP0_exact hBridge19
theorem q11EdgeS001G022082F01LogP2_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F01LogP2 := by
  have hBridge1 : q11EdgeS001G022082F01LogP2 = N3.frac (499848544497515151419944642300521170952801) (1325173872450167626668701860191906327021669671521) := rfl
  have hBridge2 : q11EdgeS001G022082F01LogP1 = N3.frac (706999677862384284849) (1151161966210735971546289) := rfl
  have hBridge3 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt4 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge8 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge10 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge9.trans hBridge8
  have hInt11 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1325173872450167626668701860191906327021669671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (706999677862384284849 : Int) * (706999677862384284849 : Int) * (1325173872450167626668701860191906327021669671521 : Int) = (499848544497515151419944642300521170952801 : Int) * 1151161966210735971546289 * 1151161966210735971546289 := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogP1 * (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (499848544497515151419944642300521170952801) (1325173872450167626668701860191906327021669671521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1325173872450167626668701860191906327021669671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1325173872450167626668701860191906327021669671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (499848544497515151419944642300521170952801 : Int) * 1325173872450167626668701860191906327021669671521 = (499848544497515151419944642300521170952801 : Int) * 1325173872450167626668701860191906327021669671521 := rfl
  have hBridge19 : (q11EdgeS001G022082F01LogP1 * (q11EdgeS001G022082F01LogY ^ 2)) = q11EdgeS001G022082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 1 q11EdgeS001G022082F01LogP1 q11EdgeS001G022082F01LogP2 q11EdgeS001G022082F01LogP1_exact hBridge19
theorem q11EdgeS001G022082F01LogP3_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F01LogP3 := by
  have hBridge1 : q11EdgeS001G022082F01LogP3 = N3.frac (353392759939724868935810111379179912020796153397392362318412049) (1525489760580830005624040997572096029124370280339019982037569885076535569) := rfl
  have hBridge2 : q11EdgeS001G022082F01LogP2 = N3.frac (499848544497515151419944642300521170952801) (1325173872450167626668701860191906327021669671521) := rfl
  have hBridge3 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt4 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge8 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge10 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge9.trans hBridge8
  have hInt11 : (1325173872450167626668701860191906327021669671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1525489760580830005624040997572096029124370280339019982037569885076535569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499848544497515151419944642300521170952801 : Int) * (706999677862384284849 : Int) * (1525489760580830005624040997572096029124370280339019982037569885076535569 : Int) = (353392759939724868935810111379179912020796153397392362318412049 : Int) * 1325173872450167626668701860191906327021669671521 * 1151161966210735971546289 := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogP2 * (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (353392759939724868935810111379179912020796153397392362318412049) (1525489760580830005624040997572096029124370280339019982037569885076535569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1525489760580830005624040997572096029124370280339019982037569885076535569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1525489760580830005624040997572096029124370280339019982037569885076535569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353392759939724868935810111379179912020796153397392362318412049 : Int) * 1525489760580830005624040997572096029124370280339019982037569885076535569 = (353392759939724868935810111379179912020796153397392362318412049 : Int) * 1525489760580830005624040997572096029124370280339019982037569885076535569 := rfl
  have hBridge19 : (q11EdgeS001G022082F01LogP2 * (q11EdgeS001G022082F01LogY ^ 2)) = q11EdgeS001G022082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 2 q11EdgeS001G022082F01LogP2 q11EdgeS001G022082F01LogP3 q11EdgeS001G022082F01LogP2_exact hBridge19
theorem q11EdgeS001G022082F01LogP4_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F01LogP4 := by
  have hBridge1 : q11EdgeS001G022082F01LogP4 = N3.frac (249848567436284384357919049921443080911788403230959881964604603875326643502169745601) (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441) := rfl
  have hBridge2 : q11EdgeS001G022082F01LogP3 = N3.frac (353392759939724868935810111379179912020796153397392362318412049) (1525489760580830005624040997572096029124370280339019982037569885076535569) := rfl
  have hBridge3 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt4 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge8 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge10 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge9.trans hBridge8
  have hInt11 : (1525489760580830005624040997572096029124370280339019982037569885076535569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (353392759939724868935810111379179912020796153397392362318412049 : Int) * (706999677862384284849 : Int) * (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 : Int) = (249848567436284384357919049921443080911788403230959881964604603875326643502169745601 : Int) * 1525489760580830005624040997572096029124370280339019982037569885076535569 * 1151161966210735971546289 := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogP3 * (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (249848567436284384357919049921443080911788403230959881964604603875326643502169745601) (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249848567436284384357919049921443080911788403230959881964604603875326643502169745601 : Int) * 1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 = (249848567436284384357919049921443080911788403230959881964604603875326643502169745601 : Int) * 1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 := rfl
  have hBridge19 : (q11EdgeS001G022082F01LogP3 * (q11EdgeS001G022082F01LogY ^ 2)) = q11EdgeS001G022082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 3 q11EdgeS001G022082F01LogP3 q11EdgeS001G022082F01LogP4 q11EdgeS001G022082F01LogP3_exact hBridge19
theorem q11EdgeS001G022082F01LogP5_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F01LogP5 := by
  have hBridge1 : q11EdgeS001G022082F01LogP5 = N3.frac (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249) (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449) := rfl
  have hBridge2 : q11EdgeS001G022082F01LogP4 = N3.frac (249848567436284384357919049921443080911788403230959881964604603875326643502169745601) (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441) := rfl
  have hBridge3 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt4 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge8 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge10 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge9.trans hBridge8
  have hInt11 : (1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249848567436284384357919049921443080911788403230959881964604603875326643502169745601 : Int) * (706999677862384284849 : Int) * (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 : Int) = (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249 : Int) * 1756085792224573137965879102668754075137119382152468607480762335946311481258252801397828038453441 * 1151161966210735971546289 := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogP4 * (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249) (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249 : Int) * 2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 = (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249 : Int) * 2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 := rfl
  have hBridge19 : (q11EdgeS001G022082F01LogP4 * (q11EdgeS001G022082F01LogY ^ 2)) = q11EdgeS001G022082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 4 q11EdgeS001G022082F01LogP4 q11EdgeS001G022082F01LogP5 q11EdgeS001G022082F01LogP4_exact hBridge19
theorem q11EdgeS001G022082F01LogP6_exact : (q11EdgeS001G022082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F01LogP6 := by
  have hBridge1 : q11EdgeS001G022082F01LogP6 = N3.frac (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401) (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761) := rfl
  have hBridge2 : q11EdgeS001G022082F01LogP5 = N3.frac (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249) (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449) := rfl
  have hBridge3 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hInt4 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge8 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge10 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge9.trans hBridge8
  have hInt11 : (2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176642856691831255970279878864897395494856487538806277922876559156423879669604660351973399716922648699249 : Int) * (706999677862384284849 : Int) * (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 : Int) = (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401 : Int) * 2021539173411977572554670650384805120441108778037379880034239030027874633011554778195312031527117854622335308724902830449 * 1151161966210735971546289 := rfl
  have hBridge15 : (q11EdgeS001G022082F01LogP5 * (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401) (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401 : Int) * 2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 = (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401 : Int) * 2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 := rfl
  have hBridge19 : (q11EdgeS001G022082F01LogP5 * (q11EdgeS001G022082F01LogY ^ 2)) = q11EdgeS001G022082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01LogY ^ 2) 5 q11EdgeS001G022082F01LogP5 q11EdgeS001G022082F01LogP6 q11EdgeS001G022082F01LogP5_exact hBridge19
def q11EdgeS001G022082F01LogPositive : QI := ⟨((2993985551759 : Rat) / 1099511627776), ((2993985551761 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082F01LogPositive_exact : logPos q11EdgeS001G022082F01LogArgument q11EdgeS001G022082F01LogK = q11EdgeS001G022082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082F01LogArgument q11EdgeS001G022082F01LogK q11EdgeS001G022082F01LogDown q11EdgeS001G022082F01LogUp q11EdgeS001G022082F01LogY q11EdgeS001G022082F01LogH0 q11EdgeS001G022082F01LogP6 q11EdgeS001G022082F01LogPositive
    q11EdgeS001G022082F01LogDown_exact q11EdgeS001G022082F01LogUp_exact q11EdgeS001G022082F01LogY_exact q11EdgeS001G022082F01LogH0_exact q11EdgeS001G022082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01LogDown = N3.frac (523166348345) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082F01LogUp = N3.frac (1046332696691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082F01LogY = N3.frac (-26589465543) (1072922162233) := rfl
  have hBridge7 : q11EdgeS001G022082F01LogH0 = N3.frac (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628) (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865) := rfl
  have hBridge8 : q11EdgeS001G022082F01LogP6 = N3.frac (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401) (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523166348345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523166348344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072922162233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072922162232 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26589465543 : Int) * 1 < (0 : Int) * 1072922162233 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26589465542 rfl
  have hBridge16 : q11EdgeS001G022082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082F01LogY) = N3.frac (26589465543) (1072922162233) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26589465543) (1072922162233))
  have hInt18 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26589465543 : Int) * (778451973021085817424571391804778957538824291202198871690387674878371697773134186784246328902703028141839059728492576215628 : Int) * (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) = (-20698621913524526954856630023936722674210028575652264944645041245490350973885161290615043737582667166339188995302272290616742044106004 : Int) * 1072922162233 * 778292581763611365433548200398149971369826879544391253813182026560731733709448589605195132137940374029599093859087589722865 := rfl
  have hBridge22 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0) = N3.frac (-20698621913524526954856630023936722674210028575652264944645041245490350973885161290615043737582667166339188995302272290616742044106004) (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20698621913524526954856630023936722674210028575652264944645041245490350973885161290615043737582667166339188995302272290616742044106004 : Int) * (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) = (-41397243827049053909713260047873445348420057151304529889290082490980701947770322581230087475165334332678377990604544581233484088212008 : Int) * 1 * 835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) = N3.frac (-41397243827049053909713260047873445348420057151304529889290082490980701947770322581230087475165334332678377990604544581233484088212008) (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2496817559593202597605488646553549879431519312962798534911058547633217288823039978947004110383580295897880327888214269370275650805909580652376715582613108313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26589465543 : Int) * (124886442777816010151361487617196860186283682154885089921087490356134514046515811779717945332650329005103070584125708948378401 : Int) * (2496817559593202597605488646553549879431519312962798534911058547633217288823039978947004110383580295897880327888214269370275650805909580652376715582613108313 : Int) = (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * 1072922162233 * 2327119009636958052097797398666058205201215473775361655286042345680962289862156622512865585992138928678138309819168450714143606057336823322153761 := rfl
  have hBridge32 : ((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) = N3.frac (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743) (2496817559593202597605488646553549879431519312962798534911058547633217288823039978947004110383580295897880327888214269370275650805909580652376715582613108313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072922162233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26589465543 : Int) * (-26589465543 : Int) * (1151161966210735971546289 : Int) = (706999677862384284849 : Int) * 1072922162233 * 1072922162233 := rfl
  have hBridge37 : (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) = N3.frac (706999677862384284849) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082F01LogY ^ 2) = (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogY) := pow_two q11EdgeS001G022082F01LogY
  have hBridge39 : (q11EdgeS001G022082F01LogY ^ 2) = N3.frac (706999677862384284849) (1151161966210735971546289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1151161966210735971546289 - (706999677862384284849 : Int) * 1) * (1151161966210735971546289 : Int) = (1150454966532873587261440 : Int) * 1 * 1151161966210735971546289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2)) = N3.frac (1150454966532873587261440) (1151161966210735971546289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2496817559593202597605488646553549879431519312962798534911058547633217288823039978947004110383580295897880327888214269370275650805909580652376715582613108313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1151161966210735971546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2495284109685954371461949320118514556322559289516623176762026412338904610016412366334643245998102756114359855603863079592145430853019101384240645980794388480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1150454966532873587261440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * 1151161966210735971546289 * (2495284109685954371461949320118514556322559289516623176762026412338904610016412366334643245998102756114359855603863079592145430853019101384240645980794388480 : Int) = (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * 2496817559593202597605488646553549879431519312962798534911058547633217288823039978947004110383580295897880327888214269370275650805909580652376715582613108313 * (1150454966532873587261440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))) = N3.frac (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743) (2495284109685954371461949320118514556322559289516623176762026412338904610016412366334643245998102756114359855603863079592145430853019101384240645980794388480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2495284109685954371461949320118514556322559289516623176762026412338904610016412366334643245998102756114359855603863079592145430853019101384240645980794388480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * (1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 : Int) = (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * 1 * 2495284109685954371461949320118514556322559289516623176762026412338904610016412366334643245998102756114359855603863079592145430853019101384240645980794388480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2)))) = N3.frac (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743) (1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G022082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G022082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046332696691 : Int) * 549755813888 - (523166348345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G022082F01LogUp - q11EdgeS001G022082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046332696690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523166348345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1046332696690 : Int) = (1 : Int) * 1099511627776 * (523166348345 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082F01LogUp - q11EdgeS001G022082F01LogDown) / q11EdgeS001G022082F01LogDown) = N3.frac (1) (1046332696690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-41397243827049053909713260047873445348420057151304529889290082490980701947770322581230087475165334332678377990604544581233484088212008 : Int) * 1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 - (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * 835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545) * (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) = (-4762566476160092701944437916670639322311829491244090533617244539585814463816655476083918895178352816585359777006647622965976049230672106440714997897334466363 : Int) * 835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 * 1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) = N3.frac (-4762566476160092701944437916670639322311829491244090533617244539585814463816655476083918895178352816585359777006647622965976049230672106440714997897334466363) (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4762566476160092701944437916670639322311829491244090533617244539585814463816655476083918895178352816585359777006647622965976049230672106440714997897334466363 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480) * (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 : Int) = (24947710218798370964305259074397185578006455848794789967251737326927225254329637435383307266362616203999240006961556064427144922365196945728373729251265715243073948413963189 : Int) * 96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogK : Rat) * L2.lo)) = N3.frac (24947710218798370964305259074397185578006455848794789967251737326927225254329637435383307266362616203999240006961556064427144922365196945728373729251265715243073948413963189) (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-41397243827049053909713260047873445348420057151304529889290082490980701947770322581230087475165334332678377990604544581233484088212008 : Int) * 1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 + (3320663767028580006713364489534677088170978527880481087581212413912783459912881676521483813681263595948801566460107420863354259114936743 : Int) * 835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545) * (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) = (-4762566476160092701433055696548238001277971359855750262038913846292220376329148764341350242351769038401051269699733029189860607995815563627758441993634207941 : Int) * 835047359675717850679656050648409058775121700495651501948973166175553128222200354541358208983325134119066218925429768981992705039557545 * 1247642054842977185730974660059257278161279644758311588381013206169452305008206183167321622999051378057179927801931539796072715426509550692120322990397194240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) = N3.frac (-4762566476160092701433055696548238001277971359855750262038913846292220376329148764341350242351769038401051269699733029189860607995815563627758441993634207941) (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046332696690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4762566476160092701433055696548238001277971359855750262038913846292220376329148764341350242351769038401051269699733029189860607995815563627758441993634207941 : Int) * 1046332696690 + (1 : Int) * 96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480) * (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) = (-4762566476068278273262345748798029128060347385407896450274466353400466904085806067882474206667551730573735689274102227773077321710439720272738306516256970949 : Int) * 96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 * 1046332696690 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogUp - q11EdgeS001G022082F01LogDown) / q11EdgeS001G022082F01LogDown)) = N3.frac (-4762566476068278273262345748798029128060347385407896450274466353400466904085806067882474206667551730573735689274102227773077321710439720272738306516256970949) (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4762566476068278273262345748798029128060347385407896450274466353400466904085806067882474206667551730573735689274102227773077321710439720272738306516256970949 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480) * (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 : Int) = (24947710218807127070592868739387062055005416563243189065172770453450329686335729647650385284403590686576292995740266736770829132692653162581054611488933031396330656509613131 : Int) * 96068438222909243301285048824562810418418532646389992305338016875047827485631876103883764970926956110402854440748728564297599087841235403293264870260583956480 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogUp - q11EdgeS001G022082F01LogDown) / q11EdgeS001G022082F01LogDown)) + ((q11EdgeS001G022082F01LogK : Rat) * L2.hi)) = N3.frac (24947710218807127070592868739387062055005416563243189065172770453450329686335729647650385284403590686576292995740266736770829132692653162581054611488933031396330656509613131) (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993985551759 : Int) * 9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 ≤ (24947710218798370964305259074397185578006455848794789967251737326927225254329637435383307266362616203999240006961556064427144922365196945728373729251265715243073948413963189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8006863938265059188754526045561864544683572337431522647704880668867396615143478335733003970592593453656240593792874281300105728453158125487496004602700530576119424733937664 rfl
  have hInt115 : (24947710218798370964305259074397185578006455848794789967251737326927225254329637435383307266362616203999240006961556064427144922365196945728373729251265715243073948413963189 : Int) * 1099511627776 < ((2993985551759 : Int)+1) * 9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154936276779843927594222049431994786296588628143694819158562407747729754869937582987600446343036973742713267515102304497928852525353246439123035911347469423880575266062335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogK : Rat) * L2.lo))) = N3.frac (2993985551759) 1099511627776 := root129_rdn_cert (2993985551759 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993985551761 : Int)-1) * 9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 < (24947710218807127070592868739387062055005416563243189065172770453450329686335729647650385284403590686576292995740266736770829132692653162581054611488933031396330656509613131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8472504400489527245534901736867523817138625484301455631878550900110631703661929288432147557231846063343320335632508705552606124536647172174233048909154332415464257833926655 rfl
  have hInt119 : (24947710218807127070592868739387062055005416563243189065172770453450329686335729647650385284403590686576292995740266736770829132692653162581054611488933031396330656509613131 : Int) * 1099511627776 ≤ (2993985551761 : Int) * 9161800215044903116348748094993859330980160965575217466863443076615126370013415918720604416935630427398953861307976585798034580978511371926619040514048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689295814555375870813846358126335513841535481273761834984892176504494666351486630288456859703784364055633525675467880245428456441864199752385991604893667584535742166073344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogUp - q11EdgeS001G022082F01LogDown) / q11EdgeS001G022082F01LogDown)) + ((q11EdgeS001G022082F01LogK : Rat) * L2.hi))) = N3.frac (2993985551761) 1099511627776 := root129_rup_cert (2993985551761 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082F01LogPositive.lo = N3.frac (2993985551759) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082F01LogPositive.hi = N3.frac (2993985551761) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993985551759 : Int) * 1099511627776 = (2993985551759 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogK : Rat) * L2.lo))) = q11EdgeS001G022082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993985551761 : Int) * 1099511627776 = (2993985551761 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082F01LogY * q11EdgeS001G022082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F01LogY) * q11EdgeS001G022082F01LogP6) / ((1 : Rat) - (q11EdgeS001G022082F01LogY ^ 2))))) + ((q11EdgeS001G022082F01LogUp - q11EdgeS001G022082F01LogDown) / q11EdgeS001G022082F01LogDown)) + ((q11EdgeS001G022082F01LogK : Rat) * L2.hi))) = q11EdgeS001G022082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082F01LogValue : QI := ⟨((2993985551759 : Rat) / 1099511627776), ((2993985551761 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082F01LogValue_exact : logI q11EdgeS001G022082F01LogArgument = q11EdgeS001G022082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082F01LogArgument q11EdgeS001G022082F01LogK q11EdgeS001G022082F01LogPositive q11EdgeS001G022082F01LogValue q11EdgeS001G022082F01LogK_exact q11EdgeS001G022082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01LogArgument = N3.frac (1493780314644160080407928499289376421656761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (1493780314644160080407928499289376421656761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1493780314644160080407928499289376421656760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F01LogPositive.lo = N3.frac (2993985551759) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082F01LogPositive.hi = N3.frac (2993985551761) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082F01LogValue.lo = N3.frac (2993985551759) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082F01LogValue.hi = N3.frac (2993985551761) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993985551759 : Int) * 1099511627776 = (2993985551759 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082F01LogPositive.lo = q11EdgeS001G022082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993985551761 : Int) * 1099511627776 = (2993985551761 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082F01LogPositive.hi = q11EdgeS001G022082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082F01AtanMagnitude : Rat := ((1221720789356917452181 : Rat) / 34331144712500000000)
def q11EdgeS001G022082F01AtanReduced : Rat := ((34331144712500000000 : Rat) / 1221720789356917452181)
def q11EdgeS001G022082F01AtanRatio : Rat := ((34331144712500000000 : Rat) / 1221720789356917452181)
def q11EdgeS001G022082F01AtanDown : Rat := ((15448494097 : Rat) / 549755813888)
def q11EdgeS001G022082F01AtanUp : Rat := ((30896988195 : Rat) / 1099511627776)
def q11EdgeS001G022082F01AtanIndex : Nat := 0
theorem q11EdgeS001G022082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082F01AtanArgument = q11EdgeS001G022082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082F01AtanArgument = N3.frac (1221720789356917452181) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (1221720789356917452181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221720789356917452181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082F01AtanMagnitude = N3.frac (1221720789356917452181) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221720789356917452181 : Int) * 34331144712500000000 = (1221720789356917452181 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082F01AtanArgument = q11EdgeS001G022082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082F01AtanMagnitude = q11EdgeS001G022082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G022082F01AtanMagnitude = N3.frac (1221720789356917452181) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (1221720789356917452181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187389644644417452180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (1221720789356917452181 : Int) = (34331144712500000000 : Int) * 1 * (1221720789356917452181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082F01AtanMagnitude) = N3.frac (34331144712500000000) (1221720789356917452181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082F01AtanReduced = N3.frac (34331144712500000000) (1221720789356917452181) := rfl
  have hInt14 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 1221720789356917452181 = (34331144712500000000 : Int) * 1221720789356917452181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082F01AtanMagnitude) = q11EdgeS001G022082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082F01AtanIndex_exact : atIdx q11EdgeS001G022082F01AtanReduced = q11EdgeS001G022082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G022082F01AtanReduced = N3.frac (34331144712500000000) (1221720789356917452181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221720789356917452181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221720789356917452180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 1221720789356917452181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947071631656917452180 rfl
  have hBridge13 : q11EdgeS001G022082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082F01AtanIndex]
theorem q11EdgeS001G022082F01AtanRatio_exact : (q11EdgeS001G022082F01AtanReduced - (q11EdgeS001G022082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082F01AtanReduced * ((q11EdgeS001G022082F01AtanIndex : Rat) / 4)) = q11EdgeS001G022082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G022082F01AtanReduced = N3.frac (34331144712500000000) (1221720789356917452181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 1221720789356917452181) * (1221720789356917452181 : Int) = (34331144712500000000 : Int) * 1221720789356917452181 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082F01AtanReduced - ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (1221720789356917452181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221720789356917452181 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082F01AtanReduced * ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082F01AtanReduced * ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (1221720789356917452181 : Int) = (34331144712500000000 : Int) * 1221720789356917452181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F01AtanReduced - ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F01AtanReduced * ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (1221720789356917452181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082F01AtanRatio = N3.frac (34331144712500000000) (1221720789356917452181) := rfl
  have hInt35 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221720789356917452181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 1221720789356917452181 = (34331144712500000000 : Int) * 1221720789356917452181 := rfl
  have hBridge38 : ((q11EdgeS001G022082F01AtanReduced - ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F01AtanReduced * ((q11EdgeS001G022082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082F01AtanDown_exact : rdn q11EdgeS001G022082F01AtanRatio = q11EdgeS001G022082F01AtanDown := by
  have hBridge1 : q11EdgeS001G022082F01AtanRatio = N3.frac (34331144712500000000) (1221720789356917452181) := rfl
  have hInt2 : 0 < (1221720789356917452181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30896988194 : Int) * 1221720789356917452181 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1129251162131083448886 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((30896988194 : Int)+1) * 1221720789356917452181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92469627225834003294 rfl
  have hBridge5 : (rdn q11EdgeS001G022082F01AtanRatio) = N3.frac (30896988194) 1099511627776 := root129_rdn_cert (30896988194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30896988194 : Int) * 549755813888 = (15448494097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082F01AtanRatio) = q11EdgeS001G022082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082F01AtanUp_exact : rup q11EdgeS001G022082F01AtanRatio = q11EdgeS001G022082F01AtanUp := by
  have hBridge1 : q11EdgeS001G022082F01AtanRatio = N3.frac (34331144712500000000) (1221720789356917452181) := rfl
  have hInt2 : 0 < (1221720789356917452181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30896988195 : Int)-1) * 1221720789356917452181 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129251162131083448885 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (30896988195 : Int) * 1221720789356917452181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92469627225834003295 rfl
  have hBridge5 : (rup q11EdgeS001G022082F01AtanRatio) = N3.frac (30896988195) 1099511627776 := root129_rup_cert (30896988195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F01AtanUp = N3.frac (30896988195) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30896988195 : Int) * 1099511627776 = (30896988195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082F01AtanRatio) = q11EdgeS001G022082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082F01AtanH0 : Rat := ((8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G022082F01AtanH1 : Rat := ((9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G022082F01AtanH2 : Rat := ((19120856617392753456471343270441384075187947080328293420909142145148105637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G022082F01AtanH3 : Rat := ((9037491009998775615879893751844984129112901618175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G022082F01AtanH4 : Rat := ((3322398100211444835833303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G022082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F01AtanP1 : Rat := ((238655969865043845409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082F01AtanP2 : Rat := ((56956671952224716055443047121989890377281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082F01AtanP3 : Rat := ((13593049785043329843213021644304754023792297736274522049752929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082F01AtanP4 : Rat := ((3244062479873341647608484655198485705986532496028257620698409784675035520520952961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082F01AtanP5 : Rat := ((774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082F01AtanP6 : Rat := ((184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082F01AtanH6_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 6 0 = q11EdgeS001G022082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082F01AtanH5_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 5 1 = q11EdgeS001G022082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238655969865043845409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH6)) = q11EdgeS001G022082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F01AtanDown ^ 2) 5 0 q11EdgeS001G022082F01AtanH6 q11EdgeS001G022082F01AtanH5 q11EdgeS001G022082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_975a177401695d03 : q11EdgeS001G022082F01AtanH4 = N3.frac (3322398100211444835833303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanH4_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 4 2 = q11EdgeS001G022082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH4 = N3.frac (3322398100211444835833303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_975a177401695d03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238655969865043845409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238655969865043845409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH5) = N3.frac (-238655969865043845409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238655969865043845409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322398100211444835833303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH5)) = N3.frac (3322398100211444835833303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322398100211444835833303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322398100211444835833303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH5)) = q11EdgeS001G022082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F01AtanDown ^ 2) 4 1 q11EdgeS001G022082F01AtanH5 q11EdgeS001G022082F01AtanH4 q11EdgeS001G022082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6074286a9344d31e : q11EdgeS001G022082F01AtanH3 = N3.frac (9037491009998775615879893751844984129112901618175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanH3_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 3 3 = q11EdgeS001G022082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH3 = N3.frac (9037491009998775615879893751844984129112901618175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6074286a9344d31e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F01AtanH4 = N3.frac (3322398100211444835833303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_975a177401695d03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-238655969865043845409 : Int) * (3322398100211444835833303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-792910140883741500772307226716722144025855927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH4) = N3.frac (-792910140883741500772307226716722144025855927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-792910140883741500772307226716722144025855927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037491009998775615879893751844984129112901618175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH4)) = N3.frac (9037491009998775615879893751844984129112901618175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037491009998775615879893751844984129112901618175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037491009998775615879893751844984129112901618175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH4)) = q11EdgeS001G022082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F01AtanDown ^ 2) 3 2 q11EdgeS001G022082F01AtanH4 q11EdgeS001G022082F01AtanH3 q11EdgeS001G022082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3fc35bfba79c8777 : q11EdgeS001G022082F01AtanH2 = N3.frac (19120856617392753456471343270441384075187947080328293420909142145148105637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanH2_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 2 4 = q11EdgeS001G022082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH2 = N3.frac (19120856617392753456471343270441384075187947080328293420909142145148105637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fc35bfba79c8777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F01AtanH3 = N3.frac (9037491009998775615879893751844984129112901618175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6074286a9344d31e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-238655969865043845409 : Int) * (9037491009998775615879893751844984129112901618175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2156851182137872459559995958106095801305398105603622000275000644708575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH3) = N3.frac (-2156851182137872459559995958106095801305398105603622000275000644708575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2156851182137872459559995958106095801305398105603622000275000644708575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120856617392753456471343270441384075187947080328293420909142145148105637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH3)) = N3.frac (19120856617392753456471343270441384075187947080328293420909142145148105637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120856617392753456471343270441384075187947080328293420909142145148105637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120856617392753456471343270441384075187947080328293420909142145148105637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH3)) = q11EdgeS001G022082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F01AtanDown ^ 2) 2 3 q11EdgeS001G022082F01AtanH3 q11EdgeS001G022082F01AtanH2 q11EdgeS001G022082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a7c1939fb421e7c : q11EdgeS001G022082F01AtanH1 = N3.frac (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanH1_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 1 5 = q11EdgeS001G022082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH1 = N3.frac (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a7c1939fb421e7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F01AtanH2 = N3.frac (19120856617392753456471343270441384075187947080328293420909142145148105637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fc35bfba79c8777
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-238655969865043845409 : Int) * (19120856617392753456471343270441384075187947080328293420909142145148105637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4563306580674309165555819430575464652839417492709346631258977338574779525354901785062229470533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH2) = N3.frac (-4563306580674309165555819430575464652839417492709346631258977338574779525354901785062229470533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4563306580674309165555819430575464652839417492709346631258977338574779525354901785062229470533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH2)) = N3.frac (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH2)) = q11EdgeS001G022082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F01AtanDown ^ 2) 1 4 q11EdgeS001G022082F01AtanH2 q11EdgeS001G022082F01AtanH1 q11EdgeS001G022082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6abf5a2f3ce3bae2 : q11EdgeS001G022082F01AtanH0 = N3.frac (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanH0_exact : hsum (-q11EdgeS001G022082F01AtanDown ^ 2) 0 6 = q11EdgeS001G022082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge8 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (-238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F01AtanH0 = N3.frac (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6abf5a2f3ce3bae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F01AtanH1 = N3.frac (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a7c1939fb421e7c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-238655969865043845409 : Int) * (9632409453140619226640108518951583489902331376733595142778245151703080623899019454763848748700347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2298832020176491088692589760683744190013980145268289259617261664865508288359888474415684645343941049493844059932656923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH1) = N3.frac (-2298832020176491088692589760683744190013980145268289259617261664865508288359888474415684645343941049493844059932656923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2298832020176491088692589760683744190013980145268289259617261664865508288359888474415684645343941049493844059932656923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH1)) = N3.frac (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F01AtanDown ^ 2)) * q11EdgeS001G022082F01AtanH1)) = q11EdgeS001G022082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F01AtanDown ^ 2) 0 5 q11EdgeS001G022082F01AtanH1 q11EdgeS001G022082F01AtanH0 q11EdgeS001G022082F01AtanH1_exact hBridge33
theorem q11EdgeS001G022082F01AtanP0_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba20c283e54483a2 : q11EdgeS001G022082F01AtanP1 = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanP1_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP1 = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba20c283e54483a2
  have hBridge2 : q11EdgeS001G022082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge10 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238655969865043845409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01AtanP0 * (q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238655969865043845409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238655969865043845409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F01AtanP0 * (q11EdgeS001G022082F01AtanDown ^ 2)) = q11EdgeS001G022082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01AtanDown ^ 2) 0 q11EdgeS001G022082F01AtanP0 q11EdgeS001G022082F01AtanP1 q11EdgeS001G022082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca435bfe1138c9b2 : q11EdgeS001G022082F01AtanP2 = N3.frac (56956671952224716055443047121989890377281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanP2_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP2 = N3.frac (56956671952224716055443047121989890377281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca435bfe1138c9b2
  have hBridge2 : q11EdgeS001G022082F01AtanP1 = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba20c283e54483a2
  have hBridge3 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge10 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238655969865043845409 : Int) * (238655969865043845409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (56956671952224716055443047121989890377281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01AtanP1 * (q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (56956671952224716055443047121989890377281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56956671952224716055443047121989890377281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (56956671952224716055443047121989890377281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F01AtanP1 * (q11EdgeS001G022082F01AtanDown ^ 2)) = q11EdgeS001G022082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01AtanDown ^ 2) 1 q11EdgeS001G022082F01AtanP1 q11EdgeS001G022082F01AtanP2 q11EdgeS001G022082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23d52f51ffcf5a60 : q11EdgeS001G022082F01AtanP3 = N3.frac (13593049785043329843213021644304754023792297736274522049752929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanP3_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP3 = N3.frac (13593049785043329843213021644304754023792297736274522049752929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23d52f51ffcf5a60
  have hBridge2 : q11EdgeS001G022082F01AtanP2 = N3.frac (56956671952224716055443047121989890377281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca435bfe1138c9b2
  have hBridge3 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge10 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56956671952224716055443047121989890377281 : Int) * (238655969865043845409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13593049785043329843213021644304754023792297736274522049752929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01AtanP2 * (q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (13593049785043329843213021644304754023792297736274522049752929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13593049785043329843213021644304754023792297736274522049752929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13593049785043329843213021644304754023792297736274522049752929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F01AtanP2 * (q11EdgeS001G022082F01AtanDown ^ 2)) = q11EdgeS001G022082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01AtanDown ^ 2) 2 q11EdgeS001G022082F01AtanP2 q11EdgeS001G022082F01AtanP3 q11EdgeS001G022082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e75f10f6638fd29 : q11EdgeS001G022082F01AtanP4 = N3.frac (3244062479873341647608484655198485705986532496028257620698409784675035520520952961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanP4_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP4 = N3.frac (3244062479873341647608484655198485705986532496028257620698409784675035520520952961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e75f10f6638fd29
  have hBridge2 : q11EdgeS001G022082F01AtanP3 = N3.frac (13593049785043329843213021644304754023792297736274522049752929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23d52f51ffcf5a60
  have hBridge3 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge10 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13593049785043329843213021644304754023792297736274522049752929 : Int) * (238655969865043845409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3244062479873341647608484655198485705986532496028257620698409784675035520520952961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01AtanP3 * (q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (3244062479873341647608484655198485705986532496028257620698409784675035520520952961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3244062479873341647608484655198485705986532496028257620698409784675035520520952961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3244062479873341647608484655198485705986532496028257620698409784675035520520952961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F01AtanP3 * (q11EdgeS001G022082F01AtanDown ^ 2)) = q11EdgeS001G022082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01AtanDown ^ 2) 3 q11EdgeS001G022082F01AtanP3 q11EdgeS001G022082F01AtanP4 q11EdgeS001G022082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be3c8bc4bdf41c70 : q11EdgeS001G022082F01AtanP5 = N3.frac (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanP5_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP5 = N3.frac (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be3c8bc4bdf41c70
  have hBridge2 : q11EdgeS001G022082F01AtanP4 = N3.frac (3244062479873341647608484655198485705986532496028257620698409784675035520520952961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e75f10f6638fd29
  have hBridge3 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge10 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3244062479873341647608484655198485705986532496028257620698409784675035520520952961 : Int) * (238655969865043845409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01AtanP4 * (q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F01AtanP4 * (q11EdgeS001G022082F01AtanDown ^ 2)) = q11EdgeS001G022082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01AtanDown ^ 2) 4 q11EdgeS001G022082F01AtanP4 q11EdgeS001G022082F01AtanP5 q11EdgeS001G022082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23eb7966130b1435 : q11EdgeS001G022082F01AtanP6 = N3.frac (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanP6_exact : (q11EdgeS001G022082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G022082F01AtanP6 = N3.frac (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_23eb7966130b1435
  have hBridge2 : q11EdgeS001G022082F01AtanP5 = N3.frac (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be3c8bc4bdf41c70
  have hBridge3 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15448494097 : Int) * (15448494097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238655969865043845409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F01AtanDown ^ 2) = (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanDown) := pow_two q11EdgeS001G022082F01AtanDown
  have hBridge10 : (q11EdgeS001G022082F01AtanDown ^ 2) = N3.frac (238655969865043845409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (774214877436971630514751564122100848123132551049922716179636435655763304645911817825985289340644806049 : Int) * (238655969865043845409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F01AtanP5 * (q11EdgeS001G022082F01AtanDown ^ 2)) = N3.frac (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F01AtanP5 * (q11EdgeS001G022082F01AtanDown ^ 2)) = q11EdgeS001G022082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F01AtanDown ^ 2) 5 q11EdgeS001G022082F01AtanP5 q11EdgeS001G022082F01AtanP6 q11EdgeS001G022082F01AtanP5_exact hBridge19
def q11EdgeS001G022082F01AtanSeries : QI := ⟨((530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Rat) / (45045 * 2 ^ 507)), ((530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G022082F01AtanShifted : QI := ⟨((530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Rat) / (45045 * 2 ^ 507)), ((530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G022082F01AtanPositive : QI := ⟨((555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971 : Rat) / (859165191650390625 * 2 ^ 507)), ((555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G022082F01AtanValue : QI := ⟨((1696219966697 : Rat) / 1099511627776), ((1696219966699 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bdfd23c92f1d152c : q11EdgeS001G022082F01AtanSeries.lo = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc7eaaa51b3d2e4a : q11EdgeS001G022082F01AtanSeries.hi = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanSeries_exact : atser q11EdgeS001G022082F01AtanRatio = q11EdgeS001G022082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082F01AtanRatio q11EdgeS001G022082F01AtanDown q11EdgeS001G022082F01AtanUp q11EdgeS001G022082F01AtanH0 q11EdgeS001G022082F01AtanP6 q11EdgeS001G022082F01AtanSeries
    q11EdgeS001G022082F01AtanDown_exact q11EdgeS001G022082F01AtanUp_exact q11EdgeS001G022082F01AtanH0_exact q11EdgeS001G022082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01AtanDown = N3.frac (15448494097) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082F01AtanUp = N3.frac (30896988195) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082F01AtanH0 = N3.frac (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6abf5a2f3ce3bae2
  have hBridge7 : q11EdgeS001G022082F01AtanP6 = N3.frac (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_23eb7966130b1435
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15448494097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15448494097 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15448494097 : Int) * (8735490062092263219026307342847164053224469000473149163824596283660665751758861536712812000037934951455783979070506859237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (134950166658634491808498127073682169049428803169768935064344761631539932417136839817348224966856801873634660357177896761720804423989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanH0) = N3.frac (134950166658634491808498127073682169049428803169768935064344761631539932417136839817348224966856801873634660357177896761720804423989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15448494097 : Int) * (184771002458666515656943572617947031353027587150396135492208258355427145824140174415825106630644746367938037625229944079041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) = N3.frac (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) / (13 : Rat)) = N3.frac (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((134950166658634491808498127073682169049428803169768935064344761631539932417136839817348224966856801873634660357177896761720804423989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanH0) - ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) / (13 : Rat))) = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((134950166658634491808498127073682169049428803169768935064344761631539932417136839817348224966856801873634660357177896761720804423989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2854433740779482153617850858650445550115920603171047750362991468698467190177787684563424583167910923569152964315128689372704989920977 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530220407713491644480948764882590329705969063905113539980021857733923511635592901548927300465451252248580433372436781734400154971422149004991953620078967513 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanH0) + ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) / (13 : Rat))) = N3.frac (530220407713491644480948764882590329705969063905113539980021857733923511635592901548927300465451252248580433372436781734400154971422149004991953620078967513) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30896988195 : Int) * 549755813888 - (15448494097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082F01AtanUp - q11EdgeS001G022082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((530220407713491644480948764882590329705969063905113539980021857733923511635592901548927300465451252248580433372436781734400154971422149004991953620078967513 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanH0) + ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F01AtanUp - q11EdgeS001G022082F01AtanDown)) = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082F01AtanSeries.lo = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdfd23c92f1d152c
  have hBridge52 : q11EdgeS001G022082F01AtanSeries.hi = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc7eaaa51b3d2e4a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanH0) - ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) / (13 : Rat))) = q11EdgeS001G022082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanH0) + ((q11EdgeS001G022082F01AtanDown * q11EdgeS001G022082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F01AtanUp - q11EdgeS001G022082F01AtanDown)) = q11EdgeS001G022082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05422d0458427ae4 : q11EdgeS001G022082F01AtanShifted.lo = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ad24f15a6e4381b : q11EdgeS001G022082F01AtanShifted.hi = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanShifted_exact : atanS q11EdgeS001G022082F01AtanReduced = q11EdgeS001G022082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082F01AtanReduced q11EdgeS001G022082F01AtanRatio q11EdgeS001G022082F01AtanIndex q11EdgeS001G022082F01AtanSeries q11EdgeS001G022082F01AtanShifted
    q11EdgeS001G022082F01AtanIndex_exact q11EdgeS001G022082F01AtanRatio_exact q11EdgeS001G022082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01AtanSeries.lo = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdfd23c92f1d152c
  have hBridge5 : q11EdgeS001G022082F01AtanSeries.hi = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc7eaaa51b3d2e4a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082F01AtanSeries.lo) = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082F01AtanSeries.hi) = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082F01AtanShifted.lo = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05422d0458427ae4
  have hBridge17 : q11EdgeS001G022082F01AtanShifted.hi = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ad24f15a6e4381b
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082F01AtanSeries.lo) = q11EdgeS001G022082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082F01AtanSeries.hi) = q11EdgeS001G022082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_995f502c60f16685 : q11EdgeS001G022082F01AtanPositive.lo = N3.frac (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_017c1c203d1f7a9d : q11EdgeS001G022082F01AtanPositive.hi = N3.frac (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F01AtanPositive_exact : atanP q11EdgeS001G022082F01AtanMagnitude = q11EdgeS001G022082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082F01AtanMagnitude q11EdgeS001G022082F01AtanReduced q11EdgeS001G022082F01AtanShifted q11EdgeS001G022082F01AtanPositive
    q11EdgeS001G022082F01AtanReduced_exact q11EdgeS001G022082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01AtanMagnitude = N3.frac (1221720789356917452181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (1221720789356917452181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187389644644417452180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082F01AtanShifted.lo = N3.frac (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05422d0458427ae4
  have hBridge24 : q11EdgeS001G022082F01AtanShifted.hi = N3.frac (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ad24f15a6e4381b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (530220407730657069706654803708589358907144988739396450543540366704925797432263417903314061007238262552840076419420961923897684430446252284346633894935149273 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F01AtanShifted.hi) = N3.frac (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (530220407713491644461167539058988518381397357454665952317718527953948150725577370670846922837519183594555901011083159034065924928718307187639108039926596903 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F01AtanShifted.lo) = N3.frac (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082F01AtanPositive.lo = N3.frac (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_995f502c60f16685
  have hBridge46 : q11EdgeS001G022082F01AtanPositive.hi = N3.frac (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_017c1c203d1f7a9d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F01AtanShifted.hi) = q11EdgeS001G022082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F01AtanShifted.lo) = q11EdgeS001G022082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082F01AtanValue_exact : atanI q11EdgeS001G022082F01AtanArgument = q11EdgeS001G022082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082F01AtanArgument q11EdgeS001G022082F01AtanMagnitude q11EdgeS001G022082F01AtanPositive q11EdgeS001G022082F01AtanValue
    q11EdgeS001G022082F01AtanMagnitude_exact q11EdgeS001G022082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01AtanArgument = N3.frac (1221720789356917452181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (1221720789356917452181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221720789356917452181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F01AtanPositive.lo = N3.frac (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_995f502c60f16685
  have hBridge10 : q11EdgeS001G022082F01AtanPositive.hi = N3.frac (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_017c1c203d1f7a9d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696219966697 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 248263263615875821572727616401471452812405712957799057518699128908936776526599435376498698165787737036883089614277354050846801141133744818893776709971025742201263275114496 rfl
  have hInt13 : (555350055784202175152945423888380444831133442174786940451675815800400241087420553158487349549267149874689221589237804392265238024864403340086864361528243622410978264944971 : Int) * 1099511627776 < ((1696219966697 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111721794813522885787487544471573478368255031583240623736854727721654890609749601060798424170199452315806584913373874949666361263918519658858136193504174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G022082F01AtanPositive.lo) = N3.frac (1696219966697) 1099511627776 := root129_rdn_cert (1696219966697 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696219966699 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 248263266009756982400642688143655703637672994389717547873761239604056764368561509663572102539344771630667225892085465094438507492391116636433131816437567210190240871350271 rfl
  have hInt17 : (555350055784529579658481602244675403618440873861505575794564551933364259964635785195555467838442377245258507787777210761579493577940280508204731798900805519483880895868597 : Int) * 1099511627776 ≤ (1696219966699 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111721792419641724959572472729389227542987750151322133381792617026534902767787526773725019796642417722022448635565763906074654912661147841318781087037632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G022082F01AtanPositive.hi) = N3.frac (1696219966699) 1099511627776 := root129_rup_cert (1696219966699 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082F01AtanValue.lo = N3.frac (1696219966697) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082F01AtanValue.hi = N3.frac (1696219966699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696219966697 : Int) * 1099511627776 = (1696219966697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082F01AtanPositive.lo) = q11EdgeS001G022082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696219966699 : Int) * 1099511627776 = (1696219966699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082F01AtanPositive.hi) = q11EdgeS001G022082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082F01 : EV := ⟨⟨((868152619923 : Rat) / 549755813888), ((434076309963 : Rat) / 274877906944)⟩, ⟨((2993985551759 : Rat) / 2199023255552), ((2993985551761 : Rat) / 2199023255552)⟩, ⟨((1696219966697 : Rat) / 1099511627776), ((1696219966699 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082F01AtU_exact : edge q11EdgeS001G022082F01U q11EdgeS001G022082Y = q11EdgeS001G022082F01 := by
  refine q11Edge082_exact q11EdgeS001G022082F01U q11EdgeS001G022082Y q11EdgeS001G022082F01LogArgument q11EdgeS001G022082F01AtanArgument q11EdgeS001G022082F01LogValue q11EdgeS001G022082F01AtanValue q11EdgeS001G022082F01
    q11EdgeS001G022082F01LogArgument_exact q11EdgeS001G022082F01AtanArgument_exact q11EdgeS001G022082F01LogValue_exact q11EdgeS001G022082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F01U = N3.frac (1221720789356917452181) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (1221720789356917452181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221720789356917452181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082F01LogValue.lo = N3.frac (2993985551759) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082F01LogValue.hi = N3.frac (2993985551761) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993985551759 : Int) * (2199023255552 : Int) = (2993985551759 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) = N3.frac (2993985551759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993985551761 : Int) * (2199023255552 : Int) = (2993985551761 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) = N3.frac (2993985551761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082F01AtanValue.lo = N3.frac (1696219966697) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082F01AtanValue.hi = N3.frac (1696219966699) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993985551759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794962296207 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) - (1 : Rat)) = N3.frac (794962296207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221720789356917452181 : Int) * (794962296207 : Int) * (688776326385117682757732925440000 : Int) = (971221964031003664665159880177467 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) - (1 : Rat))) = N3.frac (971221964031003664665159880177467) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1696219966697 : Int) * (2152426019953492758617915392 : Int) = (363957332130666485247578125 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.lo) = N3.frac (363957332130666485247578125) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((971221964031003664665159880177467 : Int) * 2152426019953492758617915392 + (363957332130666485247578125 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (1087688310312816939944384880177467 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.lo)) = N3.frac (1087688310312816939944384880177467) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993985551761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794962296209 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) - (1 : Rat)) = N3.frac (794962296209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221720789356917452181 : Int) * (794962296209 : Int) * (688776326385117682757732925440000 : Int) = (971221964033447106243873715081829 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) - (1 : Rat))) = N3.frac (971221964033447106243873715081829) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1696219966699 : Int) * (2152426019953492758617915392 : Int) = (363957332131095624556484375 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.hi) = N3.frac (363957332131095624556484375) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((971221964033447106243873715081829 : Int) * 2152426019953492758617915392 + (363957332131095624556484375 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (1087688310315397706101948715081829 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.hi)) = N3.frac (1087688310315397706101948715081829) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1736305239846 : Int) * 688776326385117682757732925440000 ≤ (1087688310312816939944384880177467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613825068556648697659021844283392 rfl
  have hInt80 : (1087688310312816939944384880177467 : Int) * 1099511627776 < ((1736305239846 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74951257828468985098711081156607 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.lo))) = N3.frac (1736305239846) 1099511627776 := root129_rdn_cert (1736305239846 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1736305239852 : Int)-1) * 688776326385117682757732925440000 < (1087688310315397706101948715081829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7525835443285294194345119842303 rfl
  have hInt84 : (1087688310315397706101948715081829 : Int) * 1099511627776 ≤ (1736305239852 : Int) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681250490941832388563387805597696 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.hi))) = N3.frac (1736305239852) 1099511627776 := root129_rup_cert (1736305239852 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082F01.g.lo = N3.frac (868152619923) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1736305239846 : Int) * 549755813888 = (868152619923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.lo))) = q11EdgeS001G022082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082F01.g.hi = N3.frac (434076309963) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1736305239852 : Int) * 274877906944 = (434076309963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F01AtanValue.hi))) = q11EdgeS001G022082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082F01.l.lo = N3.frac (2993985551759) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993985551759 : Int) * 2199023255552 = (2993985551759 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.lo) = q11EdgeS001G022082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082F01.l.hi = N3.frac (2993985551761) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993985551761 : Int) * 2199023255552 = (2993985551761 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F01LogValue.hi) = q11EdgeS001G022082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082F01.a.lo = N3.frac (1696219966697) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696219966697 : Int) * 1099511627776 = (1696219966697 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082F01AtanValue.lo = q11EdgeS001G022082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082F01.a.hi = N3.frac (1696219966699) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696219966699 : Int) * 1099511627776 = (1696219966699 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082F01AtanValue.hi = q11EdgeS001G022082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082F01_exact : edge (q11EdgeS001G022082X + frequencyEdge 1) q11EdgeS001G022082Y = q11EdgeS001G022082F01 := by
  rw [q11EdgeS001G022082F01U_exact]
  exact q11EdgeS001G022082F01AtU_exact

end Li2Lean.P0.Q11Data
end
