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
def q11EdgeS001G022082F02U : Rat := ((1534939999133860297181 : Rat) / 313219209776942845000)
def q11EdgeS001G022082F02LogArgument : Rat := ((2357219428438325666567862514799385636546761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082F02AtanArgument : Rat := ((1534939999133860297181 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082F02U_exact : q11EdgeS001G022082X + frequencyEdge 2 = q11EdgeS001G022082F02U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 2 + (5 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (1534939999133860297181 : Int) * 313219209776942845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G022082X + frequencyEdge 2) = N3.frac (1534939999133860297181) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082F02U = N3.frac (1534939999133860297181) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1534939999133860297181 : Int) * 313219209776942845000 = (1534939999133860297181 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X + frequencyEdge 2) = q11EdgeS001G022082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082F02LogArgument_exact : q11EdgeS001G022082F02U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082F02LogArgument := by
  have hBridge1 : q11EdgeS001G022082F02U = N3.frac (1534939999133860297181) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1534939999133860297181 : Int) * (1534939999133860297181 : Int) * (98106273373292528301859394396694025000000 : Int) = (2356040800941055049860206264799385636546761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082F02U * q11EdgeS001G022082F02U) = N3.frac (2356040800941055049860206264799385636546761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02U ^ 2) = (q11EdgeS001G022082F02U * q11EdgeS001G022082F02U) := pow_two q11EdgeS001G022082F02U
  have hBridge8 : (q11EdgeS001G022082F02U ^ 2) = N3.frac (2356040800941055049860206264799385636546761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2356040800941055049860206264799385636546761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (2357219428438325666567862514799385636546761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082F02U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (2357219428438325666567862514799385636546761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082F02LogArgument = N3.frac (2357219428438325666567862514799385636546761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2357219428438325666567862514799385636546761 : Int) * 98106273373292528301859394396694025000000 = (2357219428438325666567862514799385636546761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082F02U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082F02AtanArgument_exact : q11EdgeS001G022082F02U / q11EdgeS001G022082Y = q11EdgeS001G022082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G022082F02U = N3.frac (1534939999133860297181) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1534939999133860297181 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (1534939999133860297181 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082F02U / q11EdgeS001G022082Y) = N3.frac (1534939999133860297181) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082F02AtanArgument = N3.frac (1534939999133860297181) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534939999133860297181 : Int) * 34331144712500000000 = (1534939999133860297181 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082F02U / q11EdgeS001G022082Y) = q11EdgeS001G022082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082F02LogK : Int := 5
def q11EdgeS001G022082F02LogDown : Rat := ((825568437697 : Rat) / 1099511627776)
def q11EdgeS001G022082F02LogUp : Rat := ((412784218849 : Rat) / 549755813888)
def q11EdgeS001G022082F02LogY : Rat := ((-273943190079 : Rat) / 1925080065473)
theorem q11EdgeS001G022082F02LogK_exact : logRed q11EdgeS001G022082F02LogArgument = q11EdgeS001G022082F02LogK := by
  have hBridge1 : q11EdgeS001G022082F02LogArgument = N3.frac (2357219428438325666567862514799385636546761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2647035982004902075098761749597688665159 : Int) * 2357219428438325666567862514799385636546761 + (63600873114561661584690452316346861200735 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082F02LogArgument.num = (2357219428438325666567862514799385636546761 : Int) ∧ q11EdgeS001G022082F02LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (-2647035982004902075098761749597688665159) (63600873114561661584690452316346861200735) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2357219428438325666567862514799385636546761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2357219428438325666567862514799385636546761 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2357219428438325666567862514799385636546761 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2357219428438325666567862514799385636546761 : Int) * 1 * (1569700373972680452829750310347104400000000 : Int) = (2357219428438325666567862514799385636546761 : Int) * 98106273373292528301859394396694025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082F02LogArgument / pow2z (4 : Int)) = N3.frac (2357219428438325666567862514799385636546761) (1569700373972680452829750310347104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1569700373972680452829750310347104400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569700373972680452829750310347104399999999 rfl
  have hInt41 : (4 : Int) * 1569700373972680452829750310347104400000000 < (2357219428438325666567862514799385636546761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792856789424255188384586303009739309640282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G022082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2357219428438325666567862514799385636546761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G022082F02LogDown_exact : rdn (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK) = q11EdgeS001G022082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogArgument = N3.frac (2357219428438325666567862514799385636546761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139400747945360905659500620694208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2357219428438325666567862514799385636546761 : Int) * 1 * (3139400747945360905659500620694208800000000 : Int) = (2357219428438325666567862514799385636546761 : Int) * 98106273373292528301859394396694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK) = N3.frac (2357219428438325666567862514799385636546761) (3139400747945360905659500620694208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139400747945360905659500620694208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825568437697 : Int) * 3139400747945360905659500620694208800000000 ≤ (2357219428438325666567862514799385636546761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1390913667895803944325644732773969050433536 rfl
  have hInt18 : (2357219428438325666567862514799385636546761 : Int) * 1099511627776 < ((825568437697 : Int)+1) * 3139400747945360905659500620694208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1748487080049556961333855887920239749566463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK)) = N3.frac (825568437697) 1099511627776 := root129_rdn_cert (825568437697 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F02LogDown = N3.frac (825568437697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825568437697 : Int) * 1099511627776 = (825568437697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK)) = q11EdgeS001G022082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F02LogUp_exact : rup (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK) = q11EdgeS001G022082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogArgument = N3.frac (2357219428438325666567862514799385636546761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139400747945360905659500620694208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2357219428438325666567862514799385636546761 : Int) * 1 * (3139400747945360905659500620694208800000000 : Int) = (2357219428438325666567862514799385636546761 : Int) * 98106273373292528301859394396694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK) = N3.frac (2357219428438325666567862514799385636546761) (3139400747945360905659500620694208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139400747945360905659500620694208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825568437698 : Int)-1) * 3139400747945360905659500620694208800000000 < (2357219428438325666567862514799385636546761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390913667895803944325644732773969050433535 rfl
  have hInt18 : (2357219428438325666567862514799385636546761 : Int) * 1099511627776 ≤ (825568437698 : Int) * 3139400747945360905659500620694208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1748487080049556961333855887920239749566464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK)) = N3.frac (825568437698) 1099511627776 := root129_rup_cert (825568437698 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F02LogUp = N3.frac (412784218849) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825568437698 : Int) * 549755813888 = (412784218849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082F02LogArgument / pow2z q11EdgeS001G022082F02LogK)) = q11EdgeS001G022082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F02LogY_exact : logCoordinate q11EdgeS001G022082F02LogDown = q11EdgeS001G022082F02LogY := by
  have hBridge1 : q11EdgeS001G022082F02LogDown = N3.frac (825568437697) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825568437697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273943190079 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082F02LogDown - (1 : Rat)) = N3.frac (-273943190079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825568437697 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925080065473 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082F02LogDown + (1 : Rat)) = N3.frac (1925080065473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273943190079 : Int) * 1099511627776 * (1925080065473 : Int) = (-273943190079 : Int) * 1099511627776 * (1925080065473 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082F02LogDown - (1 : Rat)) / (q11EdgeS001G022082F02LogDown + (1 : Rat))) = N3.frac (-273943190079) (1925080065473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082F02LogDown = ((q11EdgeS001G022082F02LogDown - (1 : Rat)) / (q11EdgeS001G022082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082F02LogDown = N3.frac (-273943190079) (1925080065473) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt23 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273943190079 : Int) * 1925080065473 = (-273943190079 : Int) * 1925080065473 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082F02LogDown = q11EdgeS001G022082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082F02LogH0 : Rat := ((270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628 : Rat) / 269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865)
def q11EdgeS001G022082F02LogH1 : Rat := ((73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329 : Rat) / 217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555)
def q11EdgeS001G022082F02LogH2 : Rat := ((3976668383821851057474495999284796228866793016536864618369538947537566815328 : Rat) / 19595371909260127816522173299462537653438812593329950846004787212181877003265)
def q11EdgeS001G022082F02LogH3 : Rat := ((153492173156003971597254832751549211799375480084535 : Rat) / 1057513481356603840874532430390994649821119455578957)
def q11EdgeS001G022082F02LogH4 : Rat := ((41440669685812761750087188 : Rat) / 366887392589671466704659171)
def q11EdgeS001G022082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F02LogP1 : Rat := ((75044871390659124026241 : Rat) / 3705933258481529966713729)
def q11EdgeS001G022082F02LogP2 : Rat := ((5631732722040568287659064104771948146456590081 : Rat) / 13733941316319530400967953641441488958715837085441)
def q11EdgeS001G022082F02LogP3 : Rat := ((422632657832101075856351555801477879336038893570000427381716424315521 : Rat) / 50897069894182150172784865712889708190750162580077794405207239512160719489)
def q11EdgeS001G022082F02LogP4 : Rat := ((31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561 : Rat) / 188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481)
def q11EdgeS001G022082F02LogP5 : Rat := ((2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201 : Rat) / 699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649)
def q11EdgeS001G022082F02LogP6 : Rat := ((178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441 : Rat) / 2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121)
theorem q11EdgeS001G022082F02LogH6_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 6 0 = q11EdgeS001G022082F02LogH6 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082F02LogH5_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 5 1 = q11EdgeS001G022082F02LogH5 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75044871390659124026241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3705933258481529966713729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH6)) = q11EdgeS001G022082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 5 0 q11EdgeS001G022082F02LogH6 q11EdgeS001G022082F02LogH5 q11EdgeS001G022082F02LogH6_exact hBridge32
theorem q11EdgeS001G022082F02LogH4_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 4 2 = q11EdgeS001G022082F02LogH4 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH4 = N3.frac (41440669685812761750087188) (366887392589671466704659171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40765265843296829633851019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75044871390659124026241 : Int) * (1 : Int) * (40765265843296829633851019 : Int) = (75044871390659124026241 : Int) * 3705933258481529966713729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH5) = N3.frac (75044871390659124026241) (40765265843296829633851019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40765265843296829633851019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366887392589671466704659171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40765265843296829633851019 + (75044871390659124026241 : Int) * 9) * (366887392589671466704659171 : Int) = (41440669685812761750087188 : Int) * 9 * 40765265843296829633851019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH5)) = N3.frac (41440669685812761750087188) (366887392589671466704659171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366887392589671466704659171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366887392589671466704659171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41440669685812761750087188 : Int) * 366887392589671466704659171 = (41440669685812761750087188 : Int) * 366887392589671466704659171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH5)) = q11EdgeS001G022082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 4 1 q11EdgeS001G022082F02LogH5 q11EdgeS001G022082F02LogH4 q11EdgeS001G022082F02LogH5_exact hBridge32
theorem q11EdgeS001G022082F02LogH3_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 3 3 = q11EdgeS001G022082F02LogH3 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH3 = N3.frac (153492173156003971597254832751549211799375480084535) (1057513481356603840874532430390994649821119455578957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F02LogH4 = N3.frac (41440669685812761750087188) (366887392589671466704659171) := rfl
  have hInt19 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366887392589671466704659171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151073354479514834410647490055856378545874207939851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75044871390659124026241 : Int) * (41440669685812761750087188 : Int) * (151073354479514834410647490055856378545874207939851 : Int) = (345545525212733883801048956527547607643038877812 : Int) * 3705933258481529966713729 * 366887392589671466704659171 := rfl
  have hBridge23 : ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH4) = N3.frac (345545525212733883801048956527547607643038877812) (151073354479514834410647490055856378545874207939851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151073354479514834410647490055856378545874207939851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1057513481356603840874532430390994649821119455578957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151073354479514834410647490055856378545874207939851 + (345545525212733883801048956527547607643038877812 : Int) * 7) * (1057513481356603840874532430390994649821119455578957 : Int) = (153492173156003971597254832751549211799375480084535 : Int) * 7 * 151073354479514834410647490055856378545874207939851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH4)) = N3.frac (153492173156003971597254832751549211799375480084535) (1057513481356603840874532430390994649821119455578957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1057513481356603840874532430390994649821119455578957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1057513481356603840874532430390994649821119455578957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153492173156003971597254832751549211799375480084535 : Int) * 1057513481356603840874532430390994649821119455578957 = (153492173156003971597254832751549211799375480084535 : Int) * 1057513481356603840874532430390994649821119455578957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH4)) = q11EdgeS001G022082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 3 2 q11EdgeS001G022082F02LogH4 q11EdgeS001G022082F02LogH3 q11EdgeS001G022082F02LogH4_exact hBridge32
theorem q11EdgeS001G022082F02LogH2_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 2 4 = q11EdgeS001G022082F02LogH2 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH2 = N3.frac (3976668383821851057474495999284796228866793016536864618369538947537566815328) (19595371909260127816522173299462537653438812593329950846004787212181877003265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F02LogH3 = N3.frac (153492173156003971597254832751549211799375480084535) (1057513481356603840874532430390994649821119455578957) := rfl
  have hInt19 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1057513481356603840874532430390994649821119455578957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3919074381852025563304434659892507530687762518665990169200957442436375400653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75044871390659124026241 : Int) * (153492173156003971597254832751549211799375480084535 : Int) * (3919074381852025563304434659892507530687762518665990169200957442436375400653 : Int) = (11518800393965098834012267878457739635806099574174889833716301020238282935 : Int) * 3705933258481529966713729 * 1057513481356603840874532430390994649821119455578957 := rfl
  have hBridge23 : ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH3) = N3.frac (11518800393965098834012267878457739635806099574174889833716301020238282935) (3919074381852025563304434659892507530687762518665990169200957442436375400653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3919074381852025563304434659892507530687762518665990169200957442436375400653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19595371909260127816522173299462537653438812593329950846004787212181877003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3919074381852025563304434659892507530687762518665990169200957442436375400653 + (11518800393965098834012267878457739635806099574174889833716301020238282935 : Int) * 5) * (19595371909260127816522173299462537653438812593329950846004787212181877003265 : Int) = (3976668383821851057474495999284796228866793016536864618369538947537566815328 : Int) * 5 * 3919074381852025563304434659892507530687762518665990169200957442436375400653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH3)) = N3.frac (3976668383821851057474495999284796228866793016536864618369538947537566815328) (19595371909260127816522173299462537653438812593329950846004787212181877003265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19595371909260127816522173299462537653438812593329950846004787212181877003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19595371909260127816522173299462537653438812593329950846004787212181877003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3976668383821851057474495999284796228866793016536864618369538947537566815328 : Int) * 19595371909260127816522173299462537653438812593329950846004787212181877003265 = (3976668383821851057474495999284796228866793016536864618369538947537566815328 : Int) * 19595371909260127816522173299462537653438812593329950846004787212181877003265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH3)) = q11EdgeS001G022082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 2 3 q11EdgeS001G022082F02LogH3 q11EdgeS001G022082F02LogH2 q11EdgeS001G022082F02LogH3_exact hBridge32
theorem q11EdgeS001G022082F02LogH1_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 1 5 = q11EdgeS001G022082F02LogH1 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH1 = N3.frac (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329) (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F02LogH2 = N3.frac (3976668383821851057474495999284796228866793016536864618369538947537566815328) (19595371909260127816522173299462537653438812593329950846004787212181877003265) := rfl
  have hInt19 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19595371909260127816522173299462537653438812593329950846004787212181877003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72619140470841824631789613554987709928451031459036902555712150687921069640752462878731736230653325185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75044871390659124026241 : Int) * (3976668383821851057474495999284796228866793016536864618369538947537566815328 : Int) * (72619140470841824631789613554987709928451031459036902555712150687921069640752462878731736230653325185 : Int) = (298428567427211086956078999287673078277886328914547082401308841713214727289713463377839543473022048 : Int) * 3705933258481529966713729 * 19595371909260127816522173299462537653438812593329950846004787212181877003265 := rfl
  have hBridge23 : ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH2) = N3.frac (298428567427211086956078999287673078277886328914547082401308841713214727289713463377839543473022048) (72619140470841824631789613554987709928451031459036902555712150687921069640752462878731736230653325185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72619140470841824631789613554987709928451031459036902555712150687921069640752462878731736230653325185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72619140470841824631789613554987709928451031459036902555712150687921069640752462878731736230653325185 + (298428567427211086956078999287673078277886328914547082401308841713214727289713463377839543473022048 : Int) * 3) * (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 : Int) = (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329 : Int) * 3 * 72619140470841824631789613554987709928451031459036902555712150687921069640752462878731736230653325185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH2)) = N3.frac (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329) (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329 : Int) * 217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 = (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329 : Int) * 217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH2)) = q11EdgeS001G022082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 1 4 q11EdgeS001G022082F02LogH2 q11EdgeS001G022082F02LogH1 q11EdgeS001G022082F02LogH2_exact hBridge32
theorem q11EdgeS001G022082F02LogH0_exact : hsum (q11EdgeS001G022082F02LogY ^ 2) 0 6 = q11EdgeS001G022082F02LogH0 := by
  have hBridge1 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt2 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge6 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge8 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F02LogH0 = N3.frac (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628) (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F02LogH1 = N3.frac (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329) (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555) := rfl
  have hInt19 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75044871390659124026241 : Int) * (73514426173123457892657850552850729163284690445780543802916077213060713822621603268865254861072391329 : Int) * (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) = (1838960219173384965570871567760498746525151248275313173377745579519577134496511900677714825113716986129299602993912138954763 : Int) * 3705933258481529966713729 * 217857421412525473895368840664963129785353094377110707667136452063763208922257388636195208691959975555 := rfl
  have hBridge23 : ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH1) = N3.frac (1838960219173384965570871567760498746525151248275313173377745579519577134496511900677714825113716986129299602993912138954763) (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 + (1838960219173384965570871567760498746525151248275313173377745579519577134496511900677714825113716986129299602993912138954763 : Int) * 1) * (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) = (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628 : Int) * 1 * 269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH1)) = N3.frac (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628) (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628 : Int) * 269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 = (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628 : Int) * 269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F02LogY ^ 2) * q11EdgeS001G022082F02LogH1)) = q11EdgeS001G022082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 0 5 q11EdgeS001G022082F02LogH1 q11EdgeS001G022082F02LogH0 q11EdgeS001G022082F02LogH1_exact hBridge32
theorem q11EdgeS001G022082F02LogP0_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F02LogP0 := by
  have hBridge1 : q11EdgeS001G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082F02LogP1_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F02LogP1 := by
  have hBridge1 : q11EdgeS001G022082F02LogP1 = N3.frac (75044871390659124026241) (3705933258481529966713729) := rfl
  have hBridge2 : q11EdgeS001G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt4 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge8 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge10 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75044871390659124026241 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1 * 3705933258481529966713729 := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogP0 * (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75044871390659124026241 : Int) * 3705933258481529966713729 = (75044871390659124026241 : Int) * 3705933258481529966713729 := rfl
  have hBridge19 : (q11EdgeS001G022082F02LogP0 * (q11EdgeS001G022082F02LogY ^ 2)) = q11EdgeS001G022082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 0 q11EdgeS001G022082F02LogP0 q11EdgeS001G022082F02LogP1 q11EdgeS001G022082F02LogP0_exact hBridge19
theorem q11EdgeS001G022082F02LogP2_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F02LogP2 := by
  have hBridge1 : q11EdgeS001G022082F02LogP2 = N3.frac (5631732722040568287659064104771948146456590081) (13733941316319530400967953641441488958715837085441) := rfl
  have hBridge2 : q11EdgeS001G022082F02LogP1 = N3.frac (75044871390659124026241) (3705933258481529966713729) := rfl
  have hBridge3 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt4 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge8 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge10 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge9.trans hBridge8
  have hInt11 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13733941316319530400967953641441488958715837085441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75044871390659124026241 : Int) * (75044871390659124026241 : Int) * (13733941316319530400967953641441488958715837085441 : Int) = (5631732722040568287659064104771948146456590081 : Int) * 3705933258481529966713729 * 3705933258481529966713729 := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogP1 * (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (5631732722040568287659064104771948146456590081) (13733941316319530400967953641441488958715837085441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13733941316319530400967953641441488958715837085441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13733941316319530400967953641441488958715837085441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5631732722040568287659064104771948146456590081 : Int) * 13733941316319530400967953641441488958715837085441 = (5631732722040568287659064104771948146456590081 : Int) * 13733941316319530400967953641441488958715837085441 := rfl
  have hBridge19 : (q11EdgeS001G022082F02LogP1 * (q11EdgeS001G022082F02LogY ^ 2)) = q11EdgeS001G022082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 1 q11EdgeS001G022082F02LogP1 q11EdgeS001G022082F02LogP2 q11EdgeS001G022082F02LogP1_exact hBridge19
theorem q11EdgeS001G022082F02LogP3_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F02LogP3 := by
  have hBridge1 : q11EdgeS001G022082F02LogP3 = N3.frac (422632657832101075856351555801477879336038893570000427381716424315521) (50897069894182150172784865712889708190750162580077794405207239512160719489) := rfl
  have hBridge2 : q11EdgeS001G022082F02LogP2 = N3.frac (5631732722040568287659064104771948146456590081) (13733941316319530400967953641441488958715837085441) := rfl
  have hBridge3 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt4 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge8 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge10 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge9.trans hBridge8
  have hInt11 : (13733941316319530400967953641441488958715837085441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50897069894182150172784865712889708190750162580077794405207239512160719489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5631732722040568287659064104771948146456590081 : Int) * (75044871390659124026241 : Int) * (50897069894182150172784865712889708190750162580077794405207239512160719489 : Int) = (422632657832101075856351555801477879336038893570000427381716424315521 : Int) * 13733941316319530400967953641441488958715837085441 * 3705933258481529966713729 := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogP2 * (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (422632657832101075856351555801477879336038893570000427381716424315521) (50897069894182150172784865712889708190750162580077794405207239512160719489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50897069894182150172784865712889708190750162580077794405207239512160719489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50897069894182150172784865712889708190750162580077794405207239512160719489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422632657832101075856351555801477879336038893570000427381716424315521 : Int) * 50897069894182150172784865712889708190750162580077794405207239512160719489 = (422632657832101075856351555801477879336038893570000427381716424315521 : Int) * 50897069894182150172784865712889708190750162580077794405207239512160719489 := rfl
  have hBridge19 : (q11EdgeS001G022082F02LogP2 * (q11EdgeS001G022082F02LogY ^ 2)) = q11EdgeS001G022082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 2 q11EdgeS001G022082F02LogP2 q11EdgeS001G022082F02LogP3 q11EdgeS001G022082F02LogP2_exact hBridge19
theorem q11EdgeS001G022082F02LogP4_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F02LogP4 := by
  have hBridge1 : q11EdgeS001G022082F02LogP4 = N3.frac (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561) (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481) := rfl
  have hBridge2 : q11EdgeS001G022082F02LogP3 = N3.frac (422632657832101075856351555801477879336038893570000427381716424315521) (50897069894182150172784865712889708190750162580077794405207239512160719489) := rfl
  have hBridge3 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt4 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge8 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge10 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge9.trans hBridge8
  have hInt11 : (50897069894182150172784865712889708190750162580077794405207239512160719489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (422632657832101075856351555801477879336038893570000427381716424315521 : Int) * (75044871390659124026241 : Int) * (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 : Int) = (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561 : Int) * 50897069894182150172784865712889708190750162580077794405207239512160719489 * 3705933258481529966713729 := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogP3 * (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561) (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561 : Int) * 188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 = (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561 : Int) * 188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 := rfl
  have hBridge19 : (q11EdgeS001G022082F02LogP3 * (q11EdgeS001G022082F02LogY ^ 2)) = q11EdgeS001G022082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 3 q11EdgeS001G022082F02LogP3 q11EdgeS001G022082F02LogP4 q11EdgeS001G022082F02LogP3_exact hBridge19
theorem q11EdgeS001G022082F02LogP5_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F02LogP5 := by
  have hBridge1 : q11EdgeS001G022082F02LogP5 = N3.frac (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201) (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649) := rfl
  have hBridge2 : q11EdgeS001G022082F02LogP4 = N3.frac (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561) (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481) := rfl
  have hBridge3 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt4 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge8 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge10 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge9.trans hBridge8
  have hInt11 : (188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31716413452502468790171765983443222021115591841524648366448373068076869897228354154067586561 : Int) * (75044871390659124026241 : Int) * (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 : Int) = (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201 : Int) * 188621144080108635407245749493474571242729951841654292352499092695898882183772630853848665534164481 * 3705933258481529966713729 := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogP4 * (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201) (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201 : Int) * 699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 = (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201 : Int) * 699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 := rfl
  have hBridge19 : (q11EdgeS001G022082F02LogP4 * (q11EdgeS001G022082F02LogY ^ 2)) = q11EdgeS001G022082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 4 q11EdgeS001G022082F02LogP4 q11EdgeS001G022082F02LogP5 q11EdgeS001G022082F02LogP4_exact hBridge19
theorem q11EdgeS001G022082F02LogP6_exact : (q11EdgeS001G022082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F02LogP6 := by
  have hBridge1 : q11EdgeS001G022082F02LogP6 = N3.frac (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441) (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121) := rfl
  have hBridge2 : q11EdgeS001G022082F02LogP5 = N3.frac (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201) (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649) := rfl
  have hBridge3 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hInt4 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge8 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge10 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge9.trans hBridge8
  have hInt11 : (699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2380154168516018694148666716882643924546803795513929880588139085811903631305359211426920163514552275071320102947201 : Int) * (75044871390659124026241 : Int) * (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 : Int) = (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441 : Int) * 699017371099311141439108590254113365693538748295329435483577281614801572237210522599575960870904640310707246577371326859649 * 3705933258481529966713729 := rfl
  have hBridge15 : (q11EdgeS001G022082F02LogP5 * (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441) (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441 : Int) * 2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 = (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441 : Int) * 2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 := rfl
  have hBridge19 : (q11EdgeS001G022082F02LogP5 * (q11EdgeS001G022082F02LogY ^ 2)) = q11EdgeS001G022082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02LogY ^ 2) 5 q11EdgeS001G022082F02LogP5 q11EdgeS001G022082F02LogP6 q11EdgeS001G022082F02LogP5_exact hBridge19
def q11EdgeS001G022082F02LogPositive : QI := ⟨((3495552723501 : Rat) / 1099511627776), ((873888180887 : Rat) / 274877906944)⟩
theorem q11EdgeS001G022082F02LogPositive_exact : logPos q11EdgeS001G022082F02LogArgument q11EdgeS001G022082F02LogK = q11EdgeS001G022082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082F02LogArgument q11EdgeS001G022082F02LogK q11EdgeS001G022082F02LogDown q11EdgeS001G022082F02LogUp q11EdgeS001G022082F02LogY q11EdgeS001G022082F02LogH0 q11EdgeS001G022082F02LogP6 q11EdgeS001G022082F02LogPositive
    q11EdgeS001G022082F02LogDown_exact q11EdgeS001G022082F02LogUp_exact q11EdgeS001G022082F02LogY_exact q11EdgeS001G022082F02LogH0_exact q11EdgeS001G022082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02LogDown = N3.frac (825568437697) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082F02LogUp = N3.frac (412784218849) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082F02LogY = N3.frac (-273943190079) (1925080065473) := rfl
  have hBridge7 : q11EdgeS001G022082F02LogH0 = N3.frac (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628) (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865) := rfl
  have hBridge8 : q11EdgeS001G022082F02LogP6 = N3.frac (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441) (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825568437697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825568437696 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925080065473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925080065472 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273943190079 : Int) * 1 < (0 : Int) * 1925080065473 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273943190078 rfl
  have hBridge16 : q11EdgeS001G022082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082F02LogY) = N3.frac (273943190079) (1925080065473) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273943190079) (1925080065473))
  have hInt18 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273943190079 : Int) * (270960648092408174419627678815594144538537569341977145834554999001218182445822563101514459760412003505751589535281872979919628 : Int) * (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) = (-74227824324307601281889450726189868326639997098931888215029403177770367706306871523225147422913542275729322061820109406581256803346970612 : Int) * 1925080065473 * 269121687873234789454056807247833645792012418093701832661177253421698605311326051200836744935298286519622289932287960840964865 := rfl
  have hBridge22 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0) = N3.frac (-74227824324307601281889450726189868326639997098931888215029403177770367706306871523225147422913542275729322061820109406581256803346970612) (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74227824324307601281889450726189868326639997098931888215029403177770367706306871523225147422913542275729322061820109406581256803346970612 : Int) * (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) = (-148455648648615202563778901452379736653279994197863776430058806355540735412613743046450294845827084551458644123640218813162513606693941224 : Int) * 1 * 518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) = N3.frac (-148455648648615202563778901452379736653279994197863776430058806355540735412613743046450294845827084551458644123640218813162513606693941224) (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4986942478887010412684869280611697108319012648595272242794823096098058486107325072038766480553137479710140357966366869130741493387883273733594766919840364055233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273943190079 : Int) * (178618363466225826855849017150222447395033473981747173571161957170880292325694702759155718828703834269069297967733734047160871733361501441 : Int) * (4986942478887010412684869280611697108319012648595272242794823096098058486107325072038766480553137479710140357966366869130741493387883273733594766919840364055233 : Int) = (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * 1925080065473 * 2590511723813262991386904152314148785429566158375385519294370619058808436257173896655110408322300224211034231407174058329437931090964329490144421121 := rfl
  have hBridge32 : ((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) = N3.frac (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839) (4986942478887010412684869280611697108319012648595272242794823096098058486107325072038766480553137479710140357966366869130741493387883273733594766919840364055233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925080065473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273943190079 : Int) * (-273943190079 : Int) * (3705933258481529966713729 : Int) = (75044871390659124026241 : Int) * 1925080065473 * 1925080065473 := rfl
  have hBridge37 : (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) = N3.frac (75044871390659124026241) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082F02LogY ^ 2) = (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogY) := pow_two q11EdgeS001G022082F02LogY
  have hBridge39 : (q11EdgeS001G022082F02LogY ^ 2) = N3.frac (75044871390659124026241) (3705933258481529966713729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3705933258481529966713729 - (75044871390659124026241 : Int) * 1) * (3705933258481529966713729 : Int) = (3630888387090870842687488 : Int) * 1 * 3705933258481529966713729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2)) = N3.frac (3630888387090870842687488) (3705933258481529966713729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4986942478887010412684869280611697108319012648595272242794823096098058486107325072038766480553137479710140357966366869130741493387883273733594766919840364055233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3705933258481529966713729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4885957266564532290376865920091985211077202898865032206436781472188843495619005805689273289754982011842750919360688914961881962380160470660192327409200609099776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3630888387090870842687488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * 3705933258481529966713729 * (4885957266564532290376865920091985211077202898865032206436781472188843495619005805689273289754982011842750919360688914961881962380160470660192327409200609099776 : Int) = (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * 4986942478887010412684869280611697108319012648595272242794823096098058486107325072038766480553137479710140357966366869130741493387883273733594766919840364055233 * (3630888387090870842687488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))) = N3.frac (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839) (4885957266564532290376865920091985211077202898865032206436781472188843495619005805689273289754982011842750919360688914961881962380160470660192327409200609099776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4885957266564532290376865920091985211077202898865032206436781472188843495619005805689273289754982011842750919360688914961881962380160470660192327409200609099776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * (2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 : Int) = (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * 1 * 4885957266564532290376865920091985211077202898865032206436781472188843495619005805689273289754982011842750919360688914961881962380160470660192327409200609099776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2)))) = N3.frac (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839) (2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G022082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G022082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412784218849 : Int) * 1099511627776 - (825568437697 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G022082F02LogUp - q11EdgeS001G022082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825568437697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825568437697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825568437697 : Int) = (1 : Int) * 1099511627776 * (825568437697 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082F02LogUp - q11EdgeS001G022082F02LogDown) / q11EdgeS001G022082F02LogDown) = N3.frac (1) (825568437697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148455648648615202563778901452379736653279994197863776430058806355540735412613743046450294845827084551458644123640218813162513606693941224 : Int) * 2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 - (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * 518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145) * (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) = (-269512945356988280710879232572584321834418144423273250632301539944265852271715154846648051783059346869283266340189225757913934984334603334275466936907085166580671 : Int) * 518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 * 2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) = N3.frac (-269512945356988280710879232572584321834418144423273250632301539944265852271715154846648051783059346869283266340189225757913934984334603334275466936907085166580671) (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-269512945356988280710879232572584321834418144423273250632301539944265852271715154846648051783059346869283266340189225757913934984334603334275466936907085166580671 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880) * (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 : Int) = (57033038652639581043492579682772377837355808745202377422602173803026886897791555660805936461743245694983023152790918324743654876628483519515621626769611295658075745376176413821 : Int) * 940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogK : Rat) * L2.lo)) = N3.frac (57033038652639581043492579682772377837355808745202377422602173803026886897791555660805936461743245694983023152790918324743654876628483519515621626769611295658075745376176413821) (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148455648648615202563778901452379736653279994197863776430058806355540735412613743046450294845827084551458644123640218813162513606693941224 : Int) * 2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 + (48931284294628210983110790238108718803870233363549466946125825266156117004332868933674800840651493712367764723597970714941824635543587994872695403839 : Int) * 518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145) * (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) = (-269512945319311191804015510115589013351074430944293170942368450395748966816774944753311742704129750221981616181666046920743497533829398364906904180855109705624641 : Int) * 518080796511211098606517048422120935778699556764252573868319196842301864391600340194157351212428226561979191202079096392414302454692606145 * 2442978633282266145188432960045992605538601449432516103218390736094421747809502902844636644877491005921375459680344457480940981190080235330096163704600304549888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) = N3.frac (-269512945319311191804015510115589013351074430944293170942368450395748966816774944753311742704129750221981616181666046920743497533829398364906904180855109705624641) (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825568437697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-269512945319311191804015510115589013351074430944293170942368450395748966816774944753311742704129750221981616181666046920743497533829398364906904180855109705624641 : Int) * 825568437697 + (1 : Int) * 940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880) * (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) = (-269512945318171920084232453441864995740609428539364438326835824277785060174380488189127806500232723603749109208568585599401821682969545047005818861110708485057601 : Int) * 940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 * 825568437697 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogUp - q11EdgeS001G022082F02LogDown) / q11EdgeS001G022082F02LogDown)) = N3.frac (-269512945318171920084232453441864995740609428539364438326835824277785060174380488189127806500232723603749109208568585599401821682969545047005818861110708485057601) (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-269512945318171920084232453441864995740609428539364438326835824277785060174380488189127806500232723603749109208568585599401821682969545047005818861110708485057601 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880) * (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 : Int) = (57033038653379944367302194112242205268525250909280085630135581461730469386729507107806478285080036091740341319008909397301309468403418695753118183329885059973366293989369078659 : Int) * 940546773813672465897546689617707153132361558031518699739080433396352372906658617595185108277834037279729551976932616130162277758180890602087023026271117251706880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogUp - q11EdgeS001G022082F02LogDown) / q11EdgeS001G022082F02LogDown)) + ((q11EdgeS001G022082F02LogK : Rat) * L2.hi)) = N3.frac (57033038653379944367302194112242205268525250909280085630135581461730469386729507107806478285080036091740341319008909397301309468403418695753118183329885059973366293989369078659) (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495552723501 : Int) * 17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 ≤ (57033038652639581043492579682772377837355808745202377422602173803026886897791555660805936461743245694983023152790918324743654876628483519515621626769611295658075745376176413821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11873298129960106184492122547596971746113882121564598744947402738505080914403020668810441121712332090727256087165334548055295064956242019856286829447566100864234211265893892096 rfl
  have hInt115 : (57033038652639581043492579682772377837355808745202377422602173803026886897791555660805936461743245694983023152790918324743654876628483519515621626769611295658075745376176413821 : Int) * 1099511627776 < ((3495552723501 : Int)+1) * 17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6066207901337052360001489543805218522066231824043896962356224912639945729477034140668034606853533183315437088664221271077743985302029971913256303835498116735765788734106107903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogK : Rat) * L2.lo))) = N3.frac (3495552723501) 1099511627776 := root129_rdn_cert (3495552723501 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495552723548 : Int)-1) * 17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 < (57033038653379944367302194112242205268525250909280085630135581461730469386729507107806478285080036091740341319008909397301309468403418695753118183329885059973366293989369078659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694103997849752003093469866026172504797665644186076930341567080690364250340832363801990613646298463442067843508690679155255414847004469238760756918705283343760515598473232383 rfl
  have hInt119 : (57033038653379944367302194112242205268525250909280085630135581461730469386729507107806478285080036091740341319008909397301309468403418695753118183329885059973366293989369078659 : Int) * 1099511627776 ≤ (3495552723548 : Int) * 17939506031297158544493612091402190268180113945608495707303627651145026643880054809478475728565865274042693175829555819133039050258271991769543133283064217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17245402033447406541400142225376017763382448301422418776962060570454662393539222445676485114919566810600625332320865139977783635411267522530782376364358934256239484401526767616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogUp - q11EdgeS001G022082F02LogDown) / q11EdgeS001G022082F02LogDown)) + ((q11EdgeS001G022082F02LogK : Rat) * L2.hi))) = N3.frac (3495552723548) 1099511627776 := root129_rup_cert (3495552723548 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082F02LogPositive.lo = N3.frac (3495552723501) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082F02LogPositive.hi = N3.frac (873888180887) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495552723501 : Int) * 1099511627776 = (3495552723501 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogK : Rat) * L2.lo))) = q11EdgeS001G022082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495552723548 : Int) * 274877906944 = (873888180887 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082F02LogY * q11EdgeS001G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F02LogY) * q11EdgeS001G022082F02LogP6) / ((1 : Rat) - (q11EdgeS001G022082F02LogY ^ 2))))) + ((q11EdgeS001G022082F02LogUp - q11EdgeS001G022082F02LogDown) / q11EdgeS001G022082F02LogDown)) + ((q11EdgeS001G022082F02LogK : Rat) * L2.hi))) = q11EdgeS001G022082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082F02LogValue : QI := ⟨((3495552723501 : Rat) / 1099511627776), ((873888180887 : Rat) / 274877906944)⟩
theorem q11EdgeS001G022082F02LogValue_exact : logI q11EdgeS001G022082F02LogArgument = q11EdgeS001G022082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082F02LogArgument q11EdgeS001G022082F02LogK q11EdgeS001G022082F02LogPositive q11EdgeS001G022082F02LogValue q11EdgeS001G022082F02LogK_exact q11EdgeS001G022082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02LogArgument = N3.frac (2357219428438325666567862514799385636546761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (2357219428438325666567862514799385636546761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2357219428438325666567862514799385636546760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F02LogPositive.lo = N3.frac (3495552723501) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082F02LogPositive.hi = N3.frac (873888180887) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G022082F02LogValue.lo = N3.frac (3495552723501) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082F02LogValue.hi = N3.frac (873888180887) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495552723501 : Int) * 1099511627776 = (3495552723501 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082F02LogPositive.lo = q11EdgeS001G022082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873888180887 : Int) * 274877906944 = (873888180887 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G022082F02LogPositive.hi = q11EdgeS001G022082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082F02AtanMagnitude : Rat := ((1534939999133860297181 : Rat) / 34331144712500000000)
def q11EdgeS001G022082F02AtanReduced : Rat := ((34331144712500000000 : Rat) / 1534939999133860297181)
def q11EdgeS001G022082F02AtanRatio : Rat := ((34331144712500000000 : Rat) / 1534939999133860297181)
def q11EdgeS001G022082F02AtanDown : Rat := ((6148040449 : Rat) / 274877906944)
def q11EdgeS001G022082F02AtanUp : Rat := ((24592161797 : Rat) / 1099511627776)
def q11EdgeS001G022082F02AtanIndex : Nat := 0
theorem q11EdgeS001G022082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082F02AtanArgument = q11EdgeS001G022082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082F02AtanArgument = N3.frac (1534939999133860297181) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (1534939999133860297181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534939999133860297181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082F02AtanMagnitude = N3.frac (1534939999133860297181) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534939999133860297181 : Int) * 34331144712500000000 = (1534939999133860297181 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082F02AtanArgument = q11EdgeS001G022082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082F02AtanMagnitude = q11EdgeS001G022082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G022082F02AtanMagnitude = N3.frac (1534939999133860297181) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (1534939999133860297181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500608854421360297180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (1534939999133860297181 : Int) = (34331144712500000000 : Int) * 1 * (1534939999133860297181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082F02AtanMagnitude) = N3.frac (34331144712500000000) (1534939999133860297181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082F02AtanReduced = N3.frac (34331144712500000000) (1534939999133860297181) := rfl
  have hInt14 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 1534939999133860297181 = (34331144712500000000 : Int) * 1534939999133860297181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082F02AtanMagnitude) = q11EdgeS001G022082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082F02AtanIndex_exact : atIdx q11EdgeS001G022082F02AtanReduced = q11EdgeS001G022082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G022082F02AtanReduced = N3.frac (34331144712500000000) (1534939999133860297181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1534939999133860297181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534939999133860297180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 1534939999133860297181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260290841433860297180 rfl
  have hBridge13 : q11EdgeS001G022082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082F02AtanIndex]
theorem q11EdgeS001G022082F02AtanRatio_exact : (q11EdgeS001G022082F02AtanReduced - (q11EdgeS001G022082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082F02AtanReduced * ((q11EdgeS001G022082F02AtanIndex : Rat) / 4)) = q11EdgeS001G022082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G022082F02AtanReduced = N3.frac (34331144712500000000) (1534939999133860297181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 1534939999133860297181) * (1534939999133860297181 : Int) = (34331144712500000000 : Int) * 1534939999133860297181 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082F02AtanReduced - ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (1534939999133860297181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1534939999133860297181 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082F02AtanReduced * ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082F02AtanReduced * ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (1534939999133860297181 : Int) = (34331144712500000000 : Int) * 1534939999133860297181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F02AtanReduced - ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F02AtanReduced * ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (1534939999133860297181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082F02AtanRatio = N3.frac (34331144712500000000) (1534939999133860297181) := rfl
  have hInt35 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1534939999133860297181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 1534939999133860297181 = (34331144712500000000 : Int) * 1534939999133860297181 := rfl
  have hBridge38 : ((q11EdgeS001G022082F02AtanReduced - ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F02AtanReduced * ((q11EdgeS001G022082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082F02AtanDown_exact : rdn q11EdgeS001G022082F02AtanRatio = q11EdgeS001G022082F02AtanDown := by
  have hBridge1 : q11EdgeS001G022082F02AtanRatio = N3.frac (34331144712500000000) (1534939999133860297181) := rfl
  have hInt2 : 0 < (1534939999133860297181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24592161796 : Int) * 1534939999133860297181 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402298244064205302924 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((24592161796 : Int)+1) * 1534939999133860297181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132641755069654994256 rfl
  have hBridge5 : (rdn q11EdgeS001G022082F02AtanRatio) = N3.frac (24592161796) 1099511627776 := root129_rdn_cert (24592161796 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24592161796 : Int) * 274877906944 = (6148040449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082F02AtanRatio) = q11EdgeS001G022082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082F02AtanUp_exact : rup q11EdgeS001G022082F02AtanRatio = q11EdgeS001G022082F02AtanUp := by
  have hBridge1 : q11EdgeS001G022082F02AtanRatio = N3.frac (34331144712500000000) (1534939999133860297181) := rfl
  have hInt2 : 0 < (1534939999133860297181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24592161797 : Int)-1) * 1534939999133860297181 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402298244064205302923 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (24592161797 : Int) * 1534939999133860297181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1132641755069654994257 rfl
  have hBridge5 : (rup q11EdgeS001G022082F02AtanRatio) = N3.frac (24592161797) 1099511627776 := root129_rup_cert (24592161797 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F02AtanUp = N3.frac (24592161797) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24592161797 : Int) * 1099511627776 = (24592161797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082F02AtanRatio) = q11EdgeS001G022082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082F02AtanH0 : Rat := ((8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G022082F02AtanH1 : Rat := ((37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G022082F02AtanH2 : Rat := ((298825113780834693120160168390501797427643484590555832462217919223566533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G022082F02AtanH3 : Rat := ((564970266903507250409667715241906814503338796095 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G022082F02AtanH4 : Rat := ((830796315372794696516087 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G022082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F02AtanP1 : Rat := ((37798401362540121601 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G022082F02AtanP2 : Rat := ((1428719145563674921162059772467866803201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G022082F02AtanP3 : Rat := ((54003299698361168470058446872236427180110304298561676044801 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G022082F02AtanP4 : Rat := ((2041238396900197328158930305865424697998900926808029203367145205881523263846401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G022082F02AtanP5 : Rat := ((77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G022082F02AtanP6 : Rat := ((2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G022082F02AtanH6_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 6 0 = q11EdgeS001G022082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082F02AtanH5_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 5 1 = q11EdgeS001G022082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37798401362540121601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH6)) = q11EdgeS001G022082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F02AtanDown ^ 2) 5 0 q11EdgeS001G022082F02AtanH6 q11EdgeS001G022082F02AtanH5 q11EdgeS001G022082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbad09b952026bb3 : q11EdgeS001G022082F02AtanH4 = N3.frac (830796315372794696516087) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanH4_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 4 2 = q11EdgeS001G022082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH4 = N3.frac (830796315372794696516087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bbad09b952026bb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37798401362540121601 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-37798401362540121601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH5) = N3.frac (-37798401362540121601) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-37798401362540121601 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830796315372794696516087 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH5)) = N3.frac (830796315372794696516087) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830796315372794696516087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830796315372794696516087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH5)) = q11EdgeS001G022082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F02AtanDown ^ 2) 4 1 q11EdgeS001G022082F02AtanH5 q11EdgeS001G022082F02AtanH4 q11EdgeS001G022082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c97017df0976007d : q11EdgeS001G022082F02AtanH3 = N3.frac (564970266903507250409667715241906814503338796095) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanH3_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 3 3 = q11EdgeS001G022082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH3 = N3.frac (564970266903507250409667715241906814503338796095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c97017df0976007d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F02AtanH4 = N3.frac (830796315372794696516087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bbad09b952026bb3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-37798401362540121601 : Int) * (830796315372794696516087 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-31402772578980355630504094299037072032695287 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH4) = N3.frac (-31402772578980355630504094299037072032695287) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-31402772578980355630504094299037072032695287 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564970266903507250409667715241906814503338796095 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH4)) = N3.frac (564970266903507250409667715241906814503338796095) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564970266903507250409667715241906814503338796095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564970266903507250409667715241906814503338796095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH4)) = q11EdgeS001G022082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F02AtanDown ^ 2) 3 2 q11EdgeS001G022082F02AtanH4 q11EdgeS001G022082F02AtanH3 q11EdgeS001G022082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_065f1849cbbe8d17 : q11EdgeS001G022082F02AtanH2 = N3.frac (298825113780834693120160168390501797427643484590555832462217919223566533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanH2_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 2 4 = q11EdgeS001G022082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH2 = N3.frac (298825113780834693120160168390501797427643484590555832462217919223566533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_065f1849cbbe8d17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F02AtanH3 = N3.frac (564970266903507250409667715241906814503338796095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c97017df0976007d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37798401362540121601 : Int) * (564970266903507250409667715241906814503338796095 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-21354972906320184621538978874373496329034553314807041651782243948095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH3) = N3.frac (-21354972906320184621538978874373496329034553314807041651782243948095) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-21354972906320184621538978874373496329034553314807041651782243948095 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298825113780834693120160168390501797427643484590555832462217919223566533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH3)) = N3.frac (298825113780834693120160168390501797427643484590555832462217919223566533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298825113780834693120160168390501797427643484590555832462217919223566533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298825113780834693120160168390501797427643484590555832462217919223566533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH3)) = q11EdgeS001G022082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F02AtanDown ^ 2) 2 3 q11EdgeS001G022082F02AtanH3 q11EdgeS001G022082F02AtanH2 q11EdgeS001G022082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5d8ba441908af3c : q11EdgeS001G022082F02AtanH1 = N3.frac (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanH1_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 1 5 = q11EdgeS001G022082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH1 = N3.frac (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f5d8ba441908af3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F02AtanH2 = N3.frac (298825113780834693120160168390501797427643484590555832462217919223566533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_065f1849cbbe8d17
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-37798401362540121601 : Int) * (298825113780834693120160168390501797427643484590555832462217919223566533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-11295111587894708932804225736114097083279995008418088070631211457230244137986739378733979333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH2) = N3.frac (-11295111587894708932804225736114097083279995008418088070631211457230244137986739378733979333) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-11295111587894708932804225736114097083279995008418088070631211457230244137986739378733979333 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH2)) = N3.frac (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH2)) = q11EdgeS001G022082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F02AtanDown ^ 2) 1 4 q11EdgeS001G022082F02AtanH2 q11EdgeS001G022082F02AtanH1 q11EdgeS001G022082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a1a416cdfaf8691 : q11EdgeS001G022082F02AtanH0 = N3.frac (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanH0_exact : hsum (-q11EdgeS001G022082F02AtanDown ^ 2) 0 6 = q11EdgeS001G022082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge8 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (-37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F02AtanH0 = N3.frac (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a1a416cdfaf8691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F02AtanH1 = N3.frac (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f5d8ba441908af3c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-37798401362540121601 : Int) * (37633129731073408165308072096069194319147855919938083823685244292611736175488475590890449529147 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1422472142103654271198550622132428697957873298926005675452048791384879251060169830204511774668503394113506573804347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH1) = N3.frac (-1422472142103654271198550622132428697957873298926005675452048791384879251060169830204511774668503394113506573804347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1422472142103654271198550622132428697957873298926005675452048791384879251060169830204511774668503394113506573804347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH1)) = N3.frac (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F02AtanDown ^ 2)) * q11EdgeS001G022082F02AtanH1)) = q11EdgeS001G022082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F02AtanDown ^ 2) 0 5 q11EdgeS001G022082F02AtanH1 q11EdgeS001G022082F02AtanH0 q11EdgeS001G022082F02AtanH1_exact hBridge33
theorem q11EdgeS001G022082F02AtanP0_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b73b4e211677a89b : q11EdgeS001G022082F02AtanP1 = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanP1_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP1 = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b73b4e211677a89b
  have hBridge2 : q11EdgeS001G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge10 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37798401362540121601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02AtanP0 * (q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37798401362540121601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (37798401362540121601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F02AtanP0 * (q11EdgeS001G022082F02AtanDown ^ 2)) = q11EdgeS001G022082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02AtanDown ^ 2) 0 q11EdgeS001G022082F02AtanP0 q11EdgeS001G022082F02AtanP1 q11EdgeS001G022082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f4a9f02b879fddc : q11EdgeS001G022082F02AtanP2 = N3.frac (1428719145563674921162059772467866803201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanP2_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP2 = N3.frac (1428719145563674921162059772467866803201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f4a9f02b879fddc
  have hBridge2 : q11EdgeS001G022082F02AtanP1 = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b73b4e211677a89b
  have hBridge3 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge10 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37798401362540121601 : Int) * (37798401362540121601 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1428719145563674921162059772467866803201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02AtanP1 * (q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (1428719145563674921162059772467866803201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1428719145563674921162059772467866803201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1428719145563674921162059772467866803201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F02AtanP1 * (q11EdgeS001G022082F02AtanDown ^ 2)) = q11EdgeS001G022082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02AtanDown ^ 2) 1 q11EdgeS001G022082F02AtanP1 q11EdgeS001G022082F02AtanP2 q11EdgeS001G022082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc7c26aa94b8527a : q11EdgeS001G022082F02AtanP3 = N3.frac (54003299698361168470058446872236427180110304298561676044801) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanP3_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP3 = N3.frac (54003299698361168470058446872236427180110304298561676044801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc7c26aa94b8527a
  have hBridge2 : q11EdgeS001G022082F02AtanP2 = N3.frac (1428719145563674921162059772467866803201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f4a9f02b879fddc
  have hBridge3 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge10 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1428719145563674921162059772467866803201 : Int) * (37798401362540121601 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (54003299698361168470058446872236427180110304298561676044801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02AtanP2 * (q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (54003299698361168470058446872236427180110304298561676044801) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54003299698361168470058446872236427180110304298561676044801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (54003299698361168470058446872236427180110304298561676044801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F02AtanP2 * (q11EdgeS001G022082F02AtanDown ^ 2)) = q11EdgeS001G022082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02AtanDown ^ 2) 2 q11EdgeS001G022082F02AtanP2 q11EdgeS001G022082F02AtanP3 q11EdgeS001G022082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d435c3f74a73c3e : q11EdgeS001G022082F02AtanP4 = N3.frac (2041238396900197328158930305865424697998900926808029203367145205881523263846401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanP4_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP4 = N3.frac (2041238396900197328158930305865424697998900926808029203367145205881523263846401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d435c3f74a73c3e
  have hBridge2 : q11EdgeS001G022082F02AtanP3 = N3.frac (54003299698361168470058446872236427180110304298561676044801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc7c26aa94b8527a
  have hBridge3 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge10 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54003299698361168470058446872236427180110304298561676044801 : Int) * (37798401362540121601 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2041238396900197328158930305865424697998900926808029203367145205881523263846401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02AtanP3 * (q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (2041238396900197328158930305865424697998900926808029203367145205881523263846401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2041238396900197328158930305865424697998900926808029203367145205881523263846401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2041238396900197328158930305865424697998900926808029203367145205881523263846401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F02AtanP3 * (q11EdgeS001G022082F02AtanDown ^ 2)) = q11EdgeS001G022082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02AtanDown ^ 2) 3 q11EdgeS001G022082F02AtanP3 q11EdgeS001G022082F02AtanP4 q11EdgeS001G022082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b3a3ed56d70b4d1 : q11EdgeS001G022082F02AtanP5 = N3.frac (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanP5_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP5 = N3.frac (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b3a3ed56d70b4d1
  have hBridge2 : q11EdgeS001G022082F02AtanP4 = N3.frac (2041238396900197328158930305865424697998900926808029203367145205881523263846401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d435c3f74a73c3e
  have hBridge3 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge10 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2041238396900197328158930305865424697998900926808029203367145205881523263846401 : Int) * (37798401362540121601 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02AtanP4 * (q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F02AtanP4 * (q11EdgeS001G022082F02AtanDown ^ 2)) = q11EdgeS001G022082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02AtanDown ^ 2) 4 q11EdgeS001G022082F02AtanP4 q11EdgeS001G022082F02AtanP5 q11EdgeS001G022082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2b32e20fc445147 : q11EdgeS001G022082F02AtanP6 = N3.frac (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanP6_exact : (q11EdgeS001G022082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G022082F02AtanP6 = N3.frac (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2b32e20fc445147
  have hBridge2 : q11EdgeS001G022082F02AtanP5 = N3.frac (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b3a3ed56d70b4d1
  have hBridge3 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6148040449 : Int) * (6148040449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (37798401362540121601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F02AtanDown ^ 2) = (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanDown) := pow_two q11EdgeS001G022082F02AtanDown
  have hBridge10 : (q11EdgeS001G022082F02AtanDown ^ 2) = N3.frac (37798401362540121601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77155548202661632217707680243787869312801548344791781217916412889021356406206691878785625526208001 : Int) * (37798401362540121601 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F02AtanP5 * (q11EdgeS001G022082F02AtanDown ^ 2)) = N3.frac (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F02AtanP5 * (q11EdgeS001G022082F02AtanDown ^ 2)) = q11EdgeS001G022082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F02AtanDown ^ 2) 5 q11EdgeS001G022082F02AtanP5 q11EdgeS001G022082F02AtanP6 q11EdgeS001G022082F02AtanP5_exact hBridge19
def q11EdgeS001G022082F02AtanSeries : QI := ⟨((51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Rat) / (45045 * 2 ^ 494)), ((51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G022082F02AtanShifted : QI := ⟨((51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Rat) / (45045 * 2 ^ 494)), ((51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G022082F02AtanPositive : QI := ⟨((68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G022082F02AtanValue : QI := ⟨((1702520763957 : Rat) / 1099511627776), ((1702520763959 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_331a7d9d16e04568 : q11EdgeS001G022082F02AtanSeries.lo = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65a915162d59c797 : q11EdgeS001G022082F02AtanSeries.hi = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanSeries_exact : atser q11EdgeS001G022082F02AtanRatio = q11EdgeS001G022082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082F02AtanRatio q11EdgeS001G022082F02AtanDown q11EdgeS001G022082F02AtanUp q11EdgeS001G022082F02AtanH0 q11EdgeS001G022082F02AtanP6 q11EdgeS001G022082F02AtanSeries
    q11EdgeS001G022082F02AtanDown_exact q11EdgeS001G022082F02AtanUp_exact q11EdgeS001G022082F02AtanH0_exact q11EdgeS001G022082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02AtanDown = N3.frac (6148040449) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G022082F02AtanUp = N3.frac (24592161797) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082F02AtanH0 = N3.frac (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a1a416cdfaf8691
  have hBridge7 : q11EdgeS001G022082F02AtanP6 = N3.frac (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2b32e20fc445147
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6148040449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6148040449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6148040449 : Int) * (8531574494764575750137981071065218935964623162461247288352100241565579241888804503204197524048846040068071867577015493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (52452465087469350444172824956105309535351244035854046723780278839247852265247125245952756484437955706111980555302462873663676357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanH0) = N3.frac (52452465087469350444172824956105309535351244035854046723780278839247852265247125245952756484437955706111980555302462873663676357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6148040449 : Int) * (2916356378311015469464199334699353344275346823269095650880965596629601935645245697909916891550325861688699294959129601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) = N3.frac (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) / (13 : Rat)) = N3.frac (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((52452465087469350444172824956105309535351244035854046723780278839247852265247125245952756484437955706111980555302462873663676357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanH0) - ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) / (13 : Rat))) = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((52452465087469350444172824956105309535351244035854046723780278839247852265247125245952756484437955706111980555302462873663676357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (17929876977555269408530621867130513614748254862962054473266158972256210771115665465293403807479749716792902711606510588781230849 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (51521550719174742741609674288189496377388828438605032869986803630085771642781651549719208645889833147129257926103093994360482398797720750372706504269961 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanH0) + ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) / (13 : Rat))) = N3.frac (51521550719174742741609674288189496377388828438605032869986803630085771642781651549719208645889833147129257926103093994360482398797720750372706504269961) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24592161797 : Int) * 274877906944 - (6148040449 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G022082F02AtanUp - q11EdgeS001G022082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((51521550719174742741609674288189496377388828438605032869986803630085771642781651549719208645889833147129257926103093994360482398797720750372706504269961 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanH0) + ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F02AtanUp - q11EdgeS001G022082F02AtanDown)) = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082F02AtanSeries.lo = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_331a7d9d16e04568
  have hBridge52 : q11EdgeS001G022082F02AtanSeries.hi = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65a915162d59c797
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanH0) - ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) / (13 : Rat))) = q11EdgeS001G022082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanH0) + ((q11EdgeS001G022082F02AtanDown * q11EdgeS001G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F02AtanUp - q11EdgeS001G022082F02AtanDown)) = q11EdgeS001G022082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1747b6862974c58b : q11EdgeS001G022082F02AtanShifted.lo = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90ed615e2d160255 : q11EdgeS001G022082F02AtanShifted.hi = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanShifted_exact : atanS q11EdgeS001G022082F02AtanReduced = q11EdgeS001G022082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082F02AtanReduced q11EdgeS001G022082F02AtanRatio q11EdgeS001G022082F02AtanIndex q11EdgeS001G022082F02AtanSeries q11EdgeS001G022082F02AtanShifted
    q11EdgeS001G022082F02AtanIndex_exact q11EdgeS001G022082F02AtanRatio_exact q11EdgeS001G022082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02AtanSeries.lo = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_331a7d9d16e04568
  have hBridge5 : q11EdgeS001G022082F02AtanSeries.hi = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65a915162d59c797
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082F02AtanSeries.lo) = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082F02AtanSeries.hi) = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082F02AtanShifted.lo = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1747b6862974c58b
  have hBridge17 : q11EdgeS001G022082F02AtanShifted.hi = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90ed615e2d160255
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082F02AtanSeries.lo) = q11EdgeS001G022082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082F02AtanSeries.hi) = q11EdgeS001G022082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3eaaff09e91086ff : q11EdgeS001G022082F02AtanPositive.lo = N3.frac (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ae74ea551f235c6 : q11EdgeS001G022082F02AtanPositive.hi = N3.frac (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F02AtanPositive_exact : atanP q11EdgeS001G022082F02AtanMagnitude = q11EdgeS001G022082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082F02AtanMagnitude q11EdgeS001G022082F02AtanReduced q11EdgeS001G022082F02AtanShifted q11EdgeS001G022082F02AtanPositive
    q11EdgeS001G022082F02AtanReduced_exact q11EdgeS001G022082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02AtanMagnitude = N3.frac (1534939999133860297181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (1534939999133860297181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500608854421360297180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082F02AtanShifted.lo = N3.frac (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1747b6862974c58b
  have hBridge24 : q11EdgeS001G022082F02AtanShifted.hi = N3.frac (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90ed615e2d160255
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (51521550721270131563106993480816330996672998950602458475885059119710074108195532940635561251088442803410952633986905052648755037838748982715807123759241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F02AtanShifted.hi) = N3.frac (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (51521550719174742741485420240735038360387711229065818410636598223885444605281917068041473105246001585454774637717259328823107583006287631992452574486391 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F02AtanShifted.lo) = N3.frac (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082F02AtanPositive.lo = N3.frac (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3eaaff09e91086ff
  have hBridge46 : q11EdgeS001G022082F02AtanPositive.hi = N3.frac (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ae74ea551f235c6
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F02AtanShifted.hi) = q11EdgeS001G022082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F02AtanShifted.lo) = q11EdgeS001G022082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082F02AtanValue_exact : atanI q11EdgeS001G022082F02AtanArgument = q11EdgeS001G022082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082F02AtanArgument q11EdgeS001G022082F02AtanMagnitude q11EdgeS001G022082F02AtanPositive q11EdgeS001G022082F02AtanValue
    q11EdgeS001G022082F02AtanMagnitude_exact q11EdgeS001G022082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02AtanArgument = N3.frac (1534939999133860297181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (1534939999133860297181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534939999133860297181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F02AtanPositive.lo = N3.frac (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3eaaff09e91086ff
  have hBridge10 : q11EdgeS001G022082F02AtanPositive.hi = N3.frac (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ae74ea551f235c6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702520763957 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12766146181777315190977663297482950549743070826345982186360728509107721317593830655438834743741727188358021406631812287187975534232647258989060893851384978296052645888 rfl
  have hInt13 : (68043574851287508273032557575667422826739327969098302196389788235147215962088853841389829980411891095473905590594818896273604581408393686764605660398470764587774633563 : Int) * 1099511627776 < ((1702520763957 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31177342396030144203579851457527417026021180216261400779405123130368800549636276331535911635162959011921479878481863127913728860915334244642764411748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G022082F02AtanPositive.lo) = N3.frac (1702520763957) 1099511627776 := root129_rdn_cert (1702520763957 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702520763959 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12766146425964994713955493230307002549611833169821215222032754862397283087766839394626930644045558064778586771761173004858436669289447613029448117546226466087675887615 rfl
  have hInt17 : (68043574851327474643293580050143704017073880216517165070669375117187962637639149466786043921875468564039840456756570372239327944134935218875578555948903398241187666341 : Int) * 1099511627776 ≤ (1702520763959 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31177342151842464680602021524703365026152417872786167743733096777079238779463267592347815734859128135500914513352502410243267725858533890602377188053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G022082F02AtanPositive.hi) = N3.frac (1702520763959) 1099511627776 := root129_rup_cert (1702520763959 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082F02AtanValue.lo = N3.frac (1702520763957) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082F02AtanValue.hi = N3.frac (1702520763959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702520763957 : Int) * 1099511627776 = (1702520763957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082F02AtanPositive.lo) = q11EdgeS001G022082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702520763959 : Int) * 1099511627776 = (1702520763959 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082F02AtanPositive.hi) = q11EdgeS001G022082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082F02 : EV := ⟨⟨((3363449380001 : Rat) / 1099511627776), ((3363449380117 : Rat) / 1099511627776)⟩, ⟨((3495552723501 : Rat) / 2199023255552), ((873888180887 : Rat) / 549755813888)⟩, ⟨((1702520763957 : Rat) / 1099511627776), ((1702520763959 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082F02AtU_exact : edge q11EdgeS001G022082F02U q11EdgeS001G022082Y = q11EdgeS001G022082F02 := by
  refine q11Edge082_exact q11EdgeS001G022082F02U q11EdgeS001G022082Y q11EdgeS001G022082F02LogArgument q11EdgeS001G022082F02AtanArgument q11EdgeS001G022082F02LogValue q11EdgeS001G022082F02AtanValue q11EdgeS001G022082F02
    q11EdgeS001G022082F02LogArgument_exact q11EdgeS001G022082F02AtanArgument_exact q11EdgeS001G022082F02LogValue_exact q11EdgeS001G022082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F02U = N3.frac (1534939999133860297181) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (1534939999133860297181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534939999133860297181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082F02LogValue.lo = N3.frac (3495552723501) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082F02LogValue.hi = N3.frac (873888180887) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495552723501 : Int) * (2199023255552 : Int) = (3495552723501 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) = N3.frac (3495552723501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873888180887 : Int) * (549755813888 : Int) = (873888180887 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) = N3.frac (873888180887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082F02AtanValue.lo = N3.frac (1702520763957) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082F02AtanValue.hi = N3.frac (1702520763959) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495552723501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296529467949 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296529467949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1534939999133860297181 : Int) * (1296529467949 : Int) * (688776326385117682757732925440000 : Int) = (1990094940410662411934576954551769 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) - (1 : Rat))) = N3.frac (1990094940410662411934576954551769) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1702520763957 : Int) * (2152426019953492758617915392 : Int) = (365309292021523882046015625 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.lo) = N3.frac (365309292021523882046015625) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1990094940410662411934576954551769 : Int) * 2152426019953492758617915392 + (365309292021523882046015625 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (2106993913857550054189301954551769 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.lo)) = N3.frac (2106993913857550054189301954551769) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873888180887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324132366999 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) - (1 : Rat)) = N3.frac (324132366999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1534939999133860297181 : Int) * (324132366999 : Int) * (172194081596279420689433231360000 : Int) = (497523735120701147973467097129819 : Int) * 313219209776942845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) - (1 : Rat))) = N3.frac (497523735120701147973467097129819) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1702520763959 : Int) * (2152426019953492758617915392 : Int) = (365309292021953021354921875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.hi) = N3.frac (365309292021953021354921875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((497523735120701147973467097129819 : Int) * 2152426019953492758617915392 + (365309292021953021354921875 : Int) * 172194081596279420689433231360000) * (172194081596279420689433231360000 : Int) = (526748478482457389681860847129819 : Int) * 172194081596279420689433231360000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.hi)) = N3.frac (526748478482457389681860847129819) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3363449380001 : Int) * 688776326385117682757732925440000 ≤ (2106993913857550054189301954551769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249495844157784134881945524895744 rfl
  have hInt80 : (2106993913857550054189301954551769 : Int) * 1099511627776 < ((3363449380001 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439280482227333547875787400544255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.lo))) = N3.frac (3363449380001) 1099511627776 := root129_rdn_cert (3363449380001 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172194081596279420689433231360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3363449380117 : Int)-1) * 172194081596279420689433231360000 < (526748478482457389681860847129819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128093499860979439266774640492543 rfl
  have hInt84 : (526748478482457389681860847129819 : Int) * 1099511627776 ≤ (3363449380117 : Int) * 172194081596279420689433231360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44100581735299981422658590867456 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.hi))) = N3.frac (3363449380117) 1099511627776 := root129_rup_cert (3363449380117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082F02.g.lo = N3.frac (3363449380001) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3363449380001 : Int) * 1099511627776 = (3363449380001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.lo))) = q11EdgeS001G022082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082F02.g.hi = N3.frac (3363449380117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3363449380117 : Int) * 1099511627776 = (3363449380117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F02AtanValue.hi))) = q11EdgeS001G022082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082F02.l.lo = N3.frac (3495552723501) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495552723501 : Int) * 2199023255552 = (3495552723501 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.lo) = q11EdgeS001G022082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082F02.l.hi = N3.frac (873888180887) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873888180887 : Int) * 549755813888 = (873888180887 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F02LogValue.hi) = q11EdgeS001G022082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082F02.a.lo = N3.frac (1702520763957) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702520763957 : Int) * 1099511627776 = (1702520763957 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082F02AtanValue.lo = q11EdgeS001G022082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082F02.a.hi = N3.frac (1702520763959) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702520763959 : Int) * 1099511627776 = (1702520763959 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082F02AtanValue.hi = q11EdgeS001G022082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082F02_exact : edge (q11EdgeS001G022082X + frequencyEdge 2) q11EdgeS001G022082Y = q11EdgeS001G022082F02 := by
  rw [q11EdgeS001G022082F02U_exact]
  exact q11EdgeS001G022082F02AtU_exact

end Li2Lean.P0.Q11Data
end
