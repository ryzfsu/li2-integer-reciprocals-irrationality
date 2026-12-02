/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082F00U : Rat := ((2366098630509932829 : Rat) / 1054187765894605000)
def q11EdgeS004G035082F00LogArgument : Rat := ((6716635962213400011828505030091943241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082F00AtanArgument : Rat := ((338014090072847547 : Rat) / 151065145625000000)
theorem q11EdgeS004G035082F00U_exact : q11EdgeS004G035082X + frequencyEdge 0 = q11EdgeS004G035082F00U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 2 + (1 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (2366098630509932829 : Int) * 1054187765894605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G035082X + frequencyEdge 0) = N3.frac (2366098630509932829) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082F00U = N3.frac (2366098630509932829) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2366098630509932829 : Int) * 1054187765894605000 = (2366098630509932829 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X + frequencyEdge 0) = q11EdgeS004G035082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082F00LogArgument_exact : q11EdgeS004G035082F00U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082F00LogArgument := by
  have hBridge1 : q11EdgeS004G035082F00U = N3.frac (2366098630509932829) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366098630509932829 : Int) * (2366098630509932829 : Int) * (1111311845761858516815968106025000000 : Int) = (5598422729300979636437880030091943241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082F00U * q11EdgeS004G035082F00U) = N3.frac (5598422729300979636437880030091943241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00U ^ 2) = (q11EdgeS004G035082F00U * q11EdgeS004G035082F00U) := pow_two q11EdgeS004G035082F00U
  have hBridge8 : (q11EdgeS004G035082F00U ^ 2) = N3.frac (5598422729300979636437880030091943241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5598422729300979636437880030091943241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (6716635962213400011828505030091943241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082F00U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (6716635962213400011828505030091943241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082F00LogArgument = N3.frac (6716635962213400011828505030091943241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6716635962213400011828505030091943241 : Int) * 1111311845761858516815968106025000000 = (6716635962213400011828505030091943241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082F00U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082F00AtanArgument_exact : q11EdgeS004G035082F00U / q11EdgeS004G035082Y = q11EdgeS004G035082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G035082F00U = N3.frac (2366098630509932829) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2366098630509932829 : Int) * 210837553178921 * (151065145625000000 : Int) = (338014090072847547 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082F00U / q11EdgeS004G035082Y) = N3.frac (338014090072847547) (151065145625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082F00AtanArgument = N3.frac (338014090072847547) (151065145625000000) := rfl
  have hInt10 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (338014090072847547 : Int) * 151065145625000000 = (338014090072847547 : Int) * 151065145625000000 := rfl
  have hBridge13 : (q11EdgeS004G035082F00U / q11EdgeS004G035082Y) = q11EdgeS004G035082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082F00LogK : Int := 3
def q11EdgeS004G035082F00LogDown : Rat := ((51916537931 : Rat) / 68719476736)
def q11EdgeS004G035082F00LogUp : Rat := ((830664606897 : Rat) / 1099511627776)
def q11EdgeS004G035082F00LogY : Rat := ((-16802938805 : Rat) / 120636014667)
theorem q11EdgeS004G035082F00LogK_exact : logRed q11EdgeS004G035082F00LogArgument = q11EdgeS004G035082F00LogK := by
  have hBridge1 : q11EdgeS004G035082F00LogArgument = N3.frac (6716635962213400011828505030091943241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (91567651860422066459001238989890361 : Int) * 6716635962213400011828505030091943241 + (-553423942889330806841974776906216401 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082F00LogArgument.num = (6716635962213400011828505030091943241 : Int) ∧ q11EdgeS004G035082F00LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (91567651860422066459001238989890361) (-553423942889330806841974776906216401) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 6716635962213400011828505030091943241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6716635962213400011828505030091943241 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6716635962213400011828505030091943241 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8890494766094868134527744848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6716635962213400011828505030091943241 : Int) * 1 * (8890494766094868134527744848200000000 : Int) = (6716635962213400011828505030091943241 : Int) * 1111311845761858516815968106025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082F00LogArgument / pow2z (3 : Int)) = N3.frac (6716635962213400011828505030091943241) (8890494766094868134527744848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8890494766094868134527744848200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8890494766094868134527744848199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6716635962213400011828505030091943241 : Int) * 3 ≤ (4 : Int) * 8890494766094868134527744848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15412071177739272502625464302524170277 rfl
  have hBridge42 : (q11EdgeS004G035082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8890494766094868134527744848200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8890494766094868134527744848199999999 rfl
  have hInt45 : (2 : Int) * 8890494766094868134527744848200000000 ≤ (6716635962213400011828505030091943241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2368918354450463766430025393875829723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (122 : Int) - 119 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G035082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6716635962213400011828505030091943241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G035082F00LogDown_exact : rdn (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK) = q11EdgeS004G035082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogArgument = N3.frac (6716635962213400011828505030091943241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8890494766094868134527744848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6716635962213400011828505030091943241 : Int) * 1 * (8890494766094868134527744848200000000 : Int) = (6716635962213400011828505030091943241 : Int) * 1111311845761858516815968106025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK) = N3.frac (6716635962213400011828505030091943241) (8890494766094868134527744848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8890494766094868134527744848200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (830664606896 : Int) * 8890494766094868134527744848200000000 ≤ (6716635962213400011828505030091943241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2936366874531200857554182667711062016 rfl
  have hInt18 : (6716635962213400011828505030091943241 : Int) * 1099511627776 < ((830664606896 : Int)+1) * 8890494766094868134527744848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5954127891563667276973562180488937983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK)) = N3.frac (830664606896) 1099511627776 := root129_rdn_cert (830664606896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F00LogDown = N3.frac (51916537931) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (830664606896 : Int) * 68719476736 = (51916537931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK)) = q11EdgeS004G035082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F00LogUp_exact : rup (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK) = q11EdgeS004G035082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogArgument = N3.frac (6716635962213400011828505030091943241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8890494766094868134527744848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6716635962213400011828505030091943241 : Int) * 1 * (8890494766094868134527744848200000000 : Int) = (6716635962213400011828505030091943241 : Int) * 1111311845761858516815968106025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK) = N3.frac (6716635962213400011828505030091943241) (8890494766094868134527744848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8890494766094868134527744848200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((830664606897 : Int)-1) * 8890494766094868134527744848200000000 < (6716635962213400011828505030091943241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2936366874531200857554182667711062015 rfl
  have hInt18 : (6716635962213400011828505030091943241 : Int) * 1099511627776 ≤ (830664606897 : Int) * 8890494766094868134527744848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5954127891563667276973562180488937984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK)) = N3.frac (830664606897) 1099511627776 := root129_rup_cert (830664606897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F00LogUp = N3.frac (830664606897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (830664606897 : Int) * 1099511627776 = (830664606897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082F00LogArgument / pow2z q11EdgeS004G035082F00LogK)) = q11EdgeS004G035082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F00LogY_exact : logCoordinate q11EdgeS004G035082F00LogDown = q11EdgeS004G035082F00LogY := by
  have hBridge1 : q11EdgeS004G035082F00LogDown = N3.frac (51916537931) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51916537931 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16802938805 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082F00LogDown - (1 : Rat)) = N3.frac (-16802938805) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51916537931 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120636014667 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082F00LogDown + (1 : Rat)) = N3.frac (120636014667) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16802938805 : Int) * 68719476736 * (120636014667 : Int) = (-16802938805 : Int) * 68719476736 * (120636014667 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082F00LogDown - (1 : Rat)) / (q11EdgeS004G035082F00LogDown + (1 : Rat))) = N3.frac (-16802938805) (120636014667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082F00LogDown = ((q11EdgeS004G035082F00LogDown - (1 : Rat)) / (q11EdgeS004G035082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082F00LogDown = N3.frac (-16802938805) (120636014667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt23 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16802938805 : Int) * 120636014667 = (-16802938805 : Int) * 120636014667 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082F00LogDown = q11EdgeS004G035082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082F00LogH0 : Rat := ((2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788 : Rat) / 2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313)
def q11EdgeS004G035082F00LogH1 : Rat := ((55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379 : Rat) / 164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817)
def q11EdgeS004G035082F00LogH2 : Rat := ((11460439416977654527149223952624978679317667406090084136429015477728 : Rat) / 56507139521815227374850738236647966482927438857971273928095211181765)
def q11EdgeS004G035082F00LogH3 : Rat := ((112638815051289438310603922819696157444909611 : Rat) / 776567759371623831980811434782545768772551177)
def q11EdgeS004G035082F00LogH4 : Rat := ((6023132487202377917852 : Rat) / 53361176127367676776593)
def q11EdgeS004G035082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F00LogP1 : Rat := ((282338752484574828025 : Rat) / 14553048034736639120889)
def q11EdgeS004G035082F00LogP2 : Rat := ((79715171154546008625199013555458325400625 : Rat) / 211791207101351954176584936758876118756150321)
def q11EdgeS004G035082F00LogP3 : Rat := ((22506681977868884555017498065385165056658224351062348602515625 : Rat) / 3082207610280830584082767540180798171796042119525705850623375155369)
def q11EdgeS004G035082F00LogP4 : Rat := ((6354508512198564033734897331189444677310678916531351824741110423116608066750390625 : Rat) / 44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041)
def q11EdgeS004G035082F00LogP5 : Rat := ((1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625 : Rat) / 652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449)
def q11EdgeS004G035082F00LogP6 : Rat := ((506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625 : Rat) / 9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161)
theorem q11EdgeS004G035082F00LogH6_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 6 0 = q11EdgeS004G035082F00LogH6 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082F00LogH5_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 5 1 = q11EdgeS004G035082F00LogH5 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282338752484574828025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14553048034736639120889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH6)) = q11EdgeS004G035082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 5 0 q11EdgeS004G035082F00LogH6 q11EdgeS004G035082F00LogH5 q11EdgeS004G035082F00LogH6_exact hBridge32
theorem q11EdgeS004G035082F00LogH4_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 4 2 = q11EdgeS004G035082F00LogH4 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH4 = N3.frac (6023132487202377917852) (53361176127367676776593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160083528382103030329779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282338752484574828025 : Int) * (1 : Int) * (160083528382103030329779 : Int) = (282338752484574828025 : Int) * 14553048034736639120889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH5) = N3.frac (282338752484574828025) (160083528382103030329779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160083528382103030329779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53361176127367676776593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160083528382103030329779 + (282338752484574828025 : Int) * 9) * (53361176127367676776593 : Int) = (6023132487202377917852 : Int) * 9 * 160083528382103030329779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH5)) = N3.frac (6023132487202377917852) (53361176127367676776593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53361176127367676776593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53361176127367676776593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6023132487202377917852 : Int) * 53361176127367676776593 = (6023132487202377917852 : Int) * 53361176127367676776593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH5)) = q11EdgeS004G035082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 4 1 q11EdgeS004G035082F00LogH5 q11EdgeS004G035082F00LogH4 q11EdgeS004G035082F00LogH5_exact hBridge32
theorem q11EdgeS004G035082F00LogH3_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 3 3 = q11EdgeS004G035082F00LogH3 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH3 = N3.frac (112638815051289438310603922819696157444909611) (776567759371623831980811434782545768772551177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F00LogH4 = N3.frac (6023132487202377917852) (53361176127367676776593) := rfl
  have hInt19 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53361176127367676776593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (776567759371623831980811434782545768772551177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282338752484574828025 : Int) * (6023132487202377917852 : Int) * (776567759371623831980811434782545768772551177 : Int) = (1700563712486033741916574993618190477402300 : Int) * 14553048034736639120889 * 53361176127367676776593 := rfl
  have hBridge23 : ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH4) = N3.frac (1700563712486033741916574993618190477402300) (776567759371623831980811434782545768772551177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (776567759371623831980811434782545768772551177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (776567759371623831980811434782545768772551177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 776567759371623831980811434782545768772551177 + (1700563712486033741916574993618190477402300 : Int) * 7) * (776567759371623831980811434782545768772551177 : Int) = (112638815051289438310603922819696157444909611 : Int) * 7 * 776567759371623831980811434782545768772551177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH4)) = N3.frac (112638815051289438310603922819696157444909611) (776567759371623831980811434782545768772551177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (776567759371623831980811434782545768772551177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (776567759371623831980811434782545768772551177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112638815051289438310603922819696157444909611 : Int) * 776567759371623831980811434782545768772551177 = (112638815051289438310603922819696157444909611 : Int) * 776567759371623831980811434782545768772551177 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH4)) = q11EdgeS004G035082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 3 2 q11EdgeS004G035082F00LogH4 q11EdgeS004G035082F00LogH3 q11EdgeS004G035082F00LogH4_exact hBridge32
theorem q11EdgeS004G035082F00LogH2_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 2 4 = q11EdgeS004G035082F00LogH2 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH2 = N3.frac (11460439416977654527149223952624978679317667406090084136429015477728) (56507139521815227374850738236647966482927438857971273928095211181765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F00LogH3 = N3.frac (112638815051289438310603922819696157444909611) (776567759371623831980811434782545768772551177) := rfl
  have hInt19 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (776567759371623831980811434782545768772551177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11301427904363045474970147647329593296585487771594254785619042236353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282338752484574828025 : Int) * (112638815051289438310603922819696157444909611 : Int) * (11301427904363045474970147647329593296585487771594254785619042236353 : Int) = (31802302522921810435815261059077076546435926899165870161994648275 : Int) * 14553048034736639120889 * 776567759371623831980811434782545768772551177 := rfl
  have hBridge23 : ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH3) = N3.frac (31802302522921810435815261059077076546435926899165870161994648275) (11301427904363045474970147647329593296585487771594254785619042236353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11301427904363045474970147647329593296585487771594254785619042236353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56507139521815227374850738236647966482927438857971273928095211181765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11301427904363045474970147647329593296585487771594254785619042236353 + (31802302522921810435815261059077076546435926899165870161994648275 : Int) * 5) * (56507139521815227374850738236647966482927438857971273928095211181765 : Int) = (11460439416977654527149223952624978679317667406090084136429015477728 : Int) * 5 * 11301427904363045474970147647329593296585487771594254785619042236353 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH3)) = N3.frac (11460439416977654527149223952624978679317667406090084136429015477728) (56507139521815227374850738236647966482927438857971273928095211181765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56507139521815227374850738236647966482927438857971273928095211181765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56507139521815227374850738236647966482927438857971273928095211181765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11460439416977654527149223952624978679317667406090084136429015477728 : Int) * 56507139521815227374850738236647966482927438857971273928095211181765 = (11460439416977654527149223952624978679317667406090084136429015477728 : Int) * 56507139521815227374850738236647966482927438857971273928095211181765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH3)) = q11EdgeS004G035082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 2 3 q11EdgeS004G035082F00LogH3 q11EdgeS004G035082F00LogH2 q11EdgeS004G035082F00LogH3_exact hBridge32
theorem q11EdgeS004G035082F00LogH1_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 1 5 = q11EdgeS004G035082F00LogH1 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH1 = N3.frac (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379) (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F00LogH2 = N3.frac (11460439416977654527149223952624978679317667406090084136429015477728) (56507139521815227374850738236647966482927438857971273928095211181765) := rfl
  have hInt19 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56507139521815227374850738236647966482927438857971273928095211181765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282338752484574828025 : Int) * (11460439416977654527149223952624978679317667406090084136429015477728 : Int) * (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) = (647145233582903810131068043262768298940123643567240372460923264927655625639221763545440 : Int) * 14553048034736639120889 * 56507139521815227374850738236647966482927438857971273928095211181765 := rfl
  have hBridge23 : ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH2) = N3.frac (647145233582903810131068043262768298940123643567240372460923264927655625639221763545440) (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 + (647145233582903810131068043262768298940123643567240372460923264927655625639221763545440 : Int) * 3) * (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) = (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379 : Int) * 3 * 164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH2)) = N3.frac (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379) (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379 : Int) * 164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 = (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379 : Int) * 164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH2)) = q11EdgeS004G035082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 1 4 q11EdgeS004G035082F00LogH2 q11EdgeS004G035082F00LogH1 q11EdgeS004G035082F00LogH2_exact hBridge32
theorem q11EdgeS004G035082F00LogH0_exact : hsum (q11EdgeS004G035082F00LogY ^ 2) 0 6 = q11EdgeS004G035082F00LogH0 := by
  have hBridge1 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt2 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge6 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge8 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F00LogH0 = N3.frac (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788) (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F00LogH1 = N3.frac (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379) (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817) := rfl
  have hInt19 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282338752484574828025 : Int) * (55470552951352381439473504981209568996053595290821057642811171785594816429854966589371379 : Int) * (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) = (15661486719914381744702149360667568783617272772270537311923931881916287494027687151673226522115764771782096475 : Int) * 14553048034736639120889 * 164470223153308432888027310813840402091340414941761451811050745562001482412647234477477817 := rfl
  have hBridge23 : ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH1) = N3.frac (15661486719914381744702149360667568783617272772270537311923931881916287494027687151673226522115764771782096475) (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 + (15661486719914381744702149360667568783617272772270537311923931881916287494027687151673226522115764771782096475 : Int) * 1) * (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) = (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788 : Int) * 1 * 2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH1)) = N3.frac (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788) (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788 : Int) * 2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 = (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788 : Int) * 2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F00LogY ^ 2) * q11EdgeS004G035082F00LogH1)) = q11EdgeS004G035082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 0 5 q11EdgeS004G035082F00LogH1 q11EdgeS004G035082F00LogH0 q11EdgeS004G035082F00LogH1_exact hBridge32
theorem q11EdgeS004G035082F00LogP0_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F00LogP0 := by
  have hBridge1 : q11EdgeS004G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082F00LogP1_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F00LogP1 := by
  have hBridge1 : q11EdgeS004G035082F00LogP1 = N3.frac (282338752484574828025) (14553048034736639120889) := rfl
  have hBridge2 : q11EdgeS004G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt4 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge8 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge10 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (282338752484574828025 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 1 * 14553048034736639120889 := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogP0 * (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282338752484574828025 : Int) * 14553048034736639120889 = (282338752484574828025 : Int) * 14553048034736639120889 := rfl
  have hBridge19 : (q11EdgeS004G035082F00LogP0 * (q11EdgeS004G035082F00LogY ^ 2)) = q11EdgeS004G035082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 0 q11EdgeS004G035082F00LogP0 q11EdgeS004G035082F00LogP1 q11EdgeS004G035082F00LogP0_exact hBridge19
theorem q11EdgeS004G035082F00LogP2_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F00LogP2 := by
  have hBridge1 : q11EdgeS004G035082F00LogP2 = N3.frac (79715171154546008625199013555458325400625) (211791207101351954176584936758876118756150321) := rfl
  have hBridge2 : q11EdgeS004G035082F00LogP1 = N3.frac (282338752484574828025) (14553048034736639120889) := rfl
  have hBridge3 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt4 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge8 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge10 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge9.trans hBridge8
  have hInt11 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211791207101351954176584936758876118756150321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282338752484574828025 : Int) * (282338752484574828025 : Int) * (211791207101351954176584936758876118756150321 : Int) = (79715171154546008625199013555458325400625 : Int) * 14553048034736639120889 * 14553048034736639120889 := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogP1 * (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (79715171154546008625199013555458325400625) (211791207101351954176584936758876118756150321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211791207101351954176584936758876118756150321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211791207101351954176584936758876118756150321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79715171154546008625199013555458325400625 : Int) * 211791207101351954176584936758876118756150321 = (79715171154546008625199013555458325400625 : Int) * 211791207101351954176584936758876118756150321 := rfl
  have hBridge19 : (q11EdgeS004G035082F00LogP1 * (q11EdgeS004G035082F00LogY ^ 2)) = q11EdgeS004G035082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 1 q11EdgeS004G035082F00LogP1 q11EdgeS004G035082F00LogP2 q11EdgeS004G035082F00LogP1_exact hBridge19
theorem q11EdgeS004G035082F00LogP3_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F00LogP3 := by
  have hBridge1 : q11EdgeS004G035082F00LogP3 = N3.frac (22506681977868884555017498065385165056658224351062348602515625) (3082207610280830584082767540180798171796042119525705850623375155369) := rfl
  have hBridge2 : q11EdgeS004G035082F00LogP2 = N3.frac (79715171154546008625199013555458325400625) (211791207101351954176584936758876118756150321) := rfl
  have hBridge3 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt4 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge8 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge10 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge9.trans hBridge8
  have hInt11 : (211791207101351954176584936758876118756150321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3082207610280830584082767540180798171796042119525705850623375155369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79715171154546008625199013555458325400625 : Int) * (282338752484574828025 : Int) * (3082207610280830584082767540180798171796042119525705850623375155369 : Int) = (22506681977868884555017498065385165056658224351062348602515625 : Int) * 211791207101351954176584936758876118756150321 * 14553048034736639120889 := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogP2 * (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (22506681977868884555017498065385165056658224351062348602515625) (3082207610280830584082767540180798171796042119525705850623375155369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3082207610280830584082767540180798171796042119525705850623375155369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3082207610280830584082767540180798171796042119525705850623375155369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22506681977868884555017498065385165056658224351062348602515625 : Int) * 3082207610280830584082767540180798171796042119525705850623375155369 = (22506681977868884555017498065385165056658224351062348602515625 : Int) * 3082207610280830584082767540180798171796042119525705850623375155369 := rfl
  have hBridge19 : (q11EdgeS004G035082F00LogP2 * (q11EdgeS004G035082F00LogY ^ 2)) = q11EdgeS004G035082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 2 q11EdgeS004G035082F00LogP2 q11EdgeS004G035082F00LogP3 q11EdgeS004G035082F00LogP2_exact hBridge19
theorem q11EdgeS004G035082F00LogP4_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F00LogP4 := by
  have hBridge1 : q11EdgeS004G035082F00LogP4 = N3.frac (6354508512198564033734897331189444677310678916531351824741110423116608066750390625) (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041) := rfl
  have hBridge2 : q11EdgeS004G035082F00LogP3 = N3.frac (22506681977868884555017498065385165056658224351062348602515625) (3082207610280830584082767540180798171796042119525705850623375155369) := rfl
  have hBridge3 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt4 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge8 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge10 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge9.trans hBridge8
  have hInt11 : (3082207610280830584082767540180798171796042119525705850623375155369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22506681977868884555017498065385165056658224351062348602515625 : Int) * (282338752484574828025 : Int) * (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 : Int) = (6354508512198564033734897331189444677310678916531351824741110423116608066750390625 : Int) * 3082207610280830584082767540180798171796042119525705850623375155369 * 14553048034736639120889 := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogP3 * (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (6354508512198564033734897331189444677310678916531351824741110423116608066750390625) (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6354508512198564033734897331189444677310678916531351824741110423116608066750390625 : Int) * 44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 = (6354508512198564033734897331189444677310678916531351824741110423116608066750390625 : Int) * 44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 := rfl
  have hBridge19 : (q11EdgeS004G035082F00LogP3 * (q11EdgeS004G035082F00LogY ^ 2)) = q11EdgeS004G035082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 3 q11EdgeS004G035082F00LogP3 q11EdgeS004G035082F00LogP4 q11EdgeS004G035082F00LogP3_exact hBridge19
theorem q11EdgeS004G035082F00LogP5_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F00LogP5 := by
  have hBridge1 : q11EdgeS004G035082F00LogP5 = N3.frac (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625) (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449) := rfl
  have hBridge2 : q11EdgeS004G035082F00LogP4 = N3.frac (6354508512198564033734897331189444677310678916531351824741110423116608066750390625) (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041) := rfl
  have hBridge3 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt4 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge8 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge10 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge9.trans hBridge8
  have hInt11 : (44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6354508512198564033734897331189444677310678916531351824741110423116608066750390625 : Int) * (282338752484574828025 : Int) * (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 : Int) = (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625 : Int) * 44855515405447754424007448403774655115820113165934941403013839698727677021631063948403041 * 14553048034736639120889 := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogP4 * (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625) (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625 : Int) * 652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 = (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625 : Int) * 652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 := rfl
  have hBridge19 : (q11EdgeS004G035082F00LogP4 * (q11EdgeS004G035082F00LogY ^ 2)) = q11EdgeS004G035082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 4 q11EdgeS004G035082F00LogP4 q11EdgeS004G035082F00LogP5 q11EdgeS004G035082F00LogP4_exact hBridge19
theorem q11EdgeS004G035082F00LogP6_exact : (q11EdgeS004G035082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F00LogP6 := by
  have hBridge1 : q11EdgeS004G035082F00LogP6 = N3.frac (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625) (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161) := rfl
  have hBridge2 : q11EdgeS004G035082F00LogP5 = N3.frac (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625) (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449) := rfl
  have hBridge3 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hInt4 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge8 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge10 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge9.trans hBridge8
  have hInt11 : (652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1794124005986754214958814592635196658467096424769247898544500979951628595468703323041898257710947265625 : Int) * (282338752484574828025 : Int) * (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 : Int) = (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625 : Int) * 652784470318350482845308429614229190160858528460943909395854571319243815511806055280662586048516751377694223449 * 14553048034736639120889 := rfl
  have hBridge15 : (q11EdgeS004G035082F00LogP5 * (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625) (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625 : Int) * 9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 = (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625 : Int) * 9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 := rfl
  have hBridge19 : (q11EdgeS004G035082F00LogP5 * (q11EdgeS004G035082F00LogY ^ 2)) = q11EdgeS004G035082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00LogY ^ 2) 5 q11EdgeS004G035082F00LogP5 q11EdgeS004G035082F00LogP6 q11EdgeS004G035082F00LogP5_exact hBridge19
def q11EdgeS004G035082F00LogPositive : QI := ⟨((1978072290343 : Rat) / 1099511627776), ((989036145189 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082F00LogPositive_exact : logPos q11EdgeS004G035082F00LogArgument q11EdgeS004G035082F00LogK = q11EdgeS004G035082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082F00LogArgument q11EdgeS004G035082F00LogK q11EdgeS004G035082F00LogDown q11EdgeS004G035082F00LogUp q11EdgeS004G035082F00LogY q11EdgeS004G035082F00LogH0 q11EdgeS004G035082F00LogP6 q11EdgeS004G035082F00LogPositive
    q11EdgeS004G035082F00LogDown_exact q11EdgeS004G035082F00LogUp_exact q11EdgeS004G035082F00LogY_exact q11EdgeS004G035082F00LogH0_exact q11EdgeS004G035082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F00LogDown = N3.frac (51916537931) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G035082F00LogUp = N3.frac (830664606897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082F00LogY = N3.frac (-16802938805) (120636014667) := rfl
  have hBridge7 : q11EdgeS004G035082F00LogH0 = N3.frac (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788) (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313) := rfl
  have hBridge8 : q11EdgeS004G035082F00LogP6 = N3.frac (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625) (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51916537931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51916537930 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120636014667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120636014666 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16802938805 : Int) * 1 < (0 : Int) * 120636014667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16802938804 rfl
  have hBridge16 : q11EdgeS004G035082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082F00LogY) = N3.frac (16802938805) (120636014667) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16802938805) (120636014667))
  have hInt18 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16802938805 : Int) * (2409204544553866152177499724612841266040098543795731538430057360052476944370649889847436042033343853156660915788 : Int) * (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) = (-40481716530866508981199345370573924110450500507569289460448759593601621684933419337186458600437684534114279446121022353340 : Int) * 120636014667 * 2393543057833951770432797575252173697256481271023461001118133428170560656876622202695762815511228088384878819313 := rfl
  have hBridge22 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0) = N3.frac (-40481716530866508981199345370573924110450500507569289460448759593601621684933419337186458600437684534114279446121022353340) (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-40481716530866508981199345370573924110450500507569289460448759593601621684933419337186458600437684534114279446121022353340 : Int) * (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) = (-80963433061733017962398690741147848220901001015138578920897519187203243369866838674372917200875369068228558892242044706680 : Int) * 1 * 288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) = N3.frac (-80963433061733017962398690741147848220901001015138578920897519187203243369866838674372917200875369068228558892242044706680) (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1146042592068150526129585096937940429908063707084580630193129215631355709125533709748754152195257300445071870411445724119736160299520113076203387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16802938805 : Int) * (506550733652928045238766937625621279510231089971759249807327673888114048181650950753821604825857095814204401400078369140625 : Int) * (1146042592068150526129585096937940429908063707084580630193129215631355709125533709748754152195257300445071870411445724119736160299520113076203387 : Int) = (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * 120636014667 * 9500003752873068426840167781368742171264981275416130041320583404475935174218247533818408880273336760801432406054881001631324889526161 := rfl
  have hBridge32 : ((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) = N3.frac (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125) (1146042592068150526129585096937940429908063707084580630193129215631355709125533709748754152195257300445071870411445724119736160299520113076203387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120636014667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16802938805 : Int) * (-16802938805 : Int) * (14553048034736639120889 : Int) = (282338752484574828025 : Int) * 120636014667 * 120636014667 := rfl
  have hBridge37 : (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) = N3.frac (282338752484574828025) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082F00LogY ^ 2) = (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogY) := pow_two q11EdgeS004G035082F00LogY
  have hBridge39 : (q11EdgeS004G035082F00LogY ^ 2) = N3.frac (282338752484574828025) (14553048034736639120889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14553048034736639120889 - (282338752484574828025 : Int) * 1) * (14553048034736639120889 : Int) = (14270709282252064292864 : Int) * 1 * 14553048034736639120889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2)) = N3.frac (14270709282252064292864) (14553048034736639120889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1146042592068150526129585096937940429908063707084580630193129215631355709125533709748754152195257300445071870411445724119736160299520113076203387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14553048034736639120889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1123808608165508534196995469196964924782098858873190803621283398494240713202487250289713714973756799376484261835053088215893083922432909023117312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14270709282252064292864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * 14553048034736639120889 * (1123808608165508534196995469196964924782098858873190803621283398494240713202487250289713714973756799376484261835053088215893083922432909023117312 : Int) = (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * 1146042592068150526129585096937940429908063707084580630193129215631355709125533709748754152195257300445071870411445724119736160299520113076203387 * (14270709282252064292864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))) = N3.frac (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125) (1123808608165508534196995469196964924782098858873190803621283398494240713202487250289713714973756799376484261835053088215893083922432909023117312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1123808608165508534196995469196964924782098858873190803621283398494240713202487250289713714973756799376484261835053088215893083922432909023117312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * (561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 : Int) = (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * 1 * 1123808608165508534196995469196964924782098858873190803621283398494240713202487250289713714973756799376484261835053088215893083922432909023117312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2)))) = N3.frac (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125) (561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G035082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G035082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((830664606897 : Int) * 68719476736 - (51916537931 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G035082F00LogUp - q11EdgeS004G035082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (830664606896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51916537931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (830664606896 : Int) = (1 : Int) * 1099511627776 * (51916537931 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082F00LogUp - q11EdgeS004G035082F00LogDown) / q11EdgeS004G035082F00LogDown) = N3.frac (1) (830664606896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-80963433061733017962398690741147848220901001015138578920897519187203243369866838674372917200875369068228558892242044706680 : Int) * 561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 - (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * 288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771) * (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) = (-1733108423669227524187812926448466036727255166985837575151101752715142049611671611481392546129624710133558152329522433450228925115033498204681655 : Int) * 288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 * 561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) = N3.frac (-1733108423669227524187812926448466036727255166985837575151101752715142049611671611481392546129624710133558152329522433450228925115033498204681655) (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1733108423669227524187812926448466036727255166985837575151101752715142049611671611481392546129624710133558152329522433450228925115033498204681655 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216) * (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 : Int) = (5302338720451797925570352392666248123178494693883996159694410426000913891353253368825292784867990336607150126399033724847185300295394861858696857797538952263133 : Int) * 6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogK : Rat) * L2.lo)) = N3.frac (5302338720451797925570352392666248123178494693883996159694410426000913891353253368825292784867990336607150126399033724847185300295394861858696857797538952263133) (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-80963433061733017962398690741147848220901001015138578920897519187203243369866838674372917200875369068228558892242044706680 : Int) * 561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 + (8511540979198004053215272466580566359716213376203919852705234944924976768457102449386533045775769462641098206487173158874122314453125 : Int) * 288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771) * (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) = (-1733108423481973622645456837277730042462482707072080880874615515955626880823322122575336292243120983126491224151418272907511115619802807286712905 : Int) * 288747495430952635028501585225963262365864492271997043431989647640446746380581350453823889950765726773580613587660710863771 * 561904304082754267098497734598482462391049429436595401810641699247120356601243625144856857486878399688242130917526544107946541961216454511558656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) = N3.frac (-1733108423481973622645456837277730042462482707072080880874615515955626880823322122575336292243120983126491224151418272907511115619802807286712905) (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (830664606896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1733108423481973622645456837277730042462482707072080880874615515955626880823322122575336292243120983126491224151418272907511115619802807286712905 : Int) * 830664606896 + (1 : Int) * 6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216) * (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) = (-1733108423474532656347389731316295412443904693180327747388160283726732358002364428520131072625120852933598973071517070914439419725978757149313609 : Int) * 6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 * 830664606896 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogUp - q11EdgeS004G035082F00LogDown) / q11EdgeS004G035082F00LogDown)) = N3.frac (-1733108423474532656347389731316295412443904693180327747388160283726732358002364428520131072625120852933598973071517070914439419725978757149313609) (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1733108423474532656347389731316295412443904693180327747388160283726732358002364428520131072625120852933598973071517070914439419725978757149313609 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216) * (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 : Int) = (5302338720544635673076954697681288289603055669458136588724755436834567026590498146045263700315389903653191355434922563484299584672174950765428597740433002383907 : Int) * 6180947344910296938083475080583307086301543723802549419917058691718323922613679876593425432355662396570663440092791985187411961573380999627145216 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogUp - q11EdgeS004G035082F00LogDown) / q11EdgeS004G035082F00LogDown)) + ((q11EdgeS004G035082F00LogK : Rat) * L2.hi)) = N3.frac (5302338720544635673076954697681288289603055669458136588724755436834567026590498146045263700315389903653191355434922563484299584672174950765428597740433002383907) (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1978072290343 : Int) * 2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 ≤ (5302338720451797925570352392666248123178494693883996159694410426000913891353253368825292784867990336607150126399033724847185300295394861858696857797538952263133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317304598840576623169338845354400926559924222718657810983959390837684006647400480287925601610170321801198089829995506022186380958854859364451649602923903582208 rfl
  have hInt115 : (5302338720451797925570352392666248123178494693883996159694410426000913891353253368825292784867990336607150126399033724847185300295394861858696857797538952263133 : Int) * 1099511627776 < ((1978072290343 : Int)+1) * 2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2630000768109600063157391444382970082456848869457087876461232322361132255890403110769577827972264521534269935421770691748605608164194399643548350397076096417791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogK : Rat) * L2.lo))) = N3.frac (1978072290343) 1099511627776 := root129_rdn_cert (1978072290343 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1978072290378 : Int)-1) * 2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 < (5302338720544635673076954697681288289603055669458136588724755436834567026590498146045263700315389903653191355434922563484299584672174950765428597740433002383907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185105002576154982220970541774766779679358383908952598437754627346800022846783643279970264877825322453057324153672964270100002201795681868605982200474036600831 rfl
  have hInt119 : (5302338720544635673076954697681288289603055669458136588724755436834567026590498146045263700315389903653191355434922563484299584672174950765428597740433002383907 : Int) * 1099511627776 ≤ (1978072290378 : Int) * 2947305366950176686326730289737371009016773092175745687445191713198816262537803591057503429582434843335468025251766197770791989123049259008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 762200364374021704105759747962604229337414708266793089007437085852016239691019947777533164704609520882410701098093233500691986921253577139394017799525963399168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogUp - q11EdgeS004G035082F00LogDown) / q11EdgeS004G035082F00LogDown)) + ((q11EdgeS004G035082F00LogK : Rat) * L2.hi))) = N3.frac (1978072290378) 1099511627776 := root129_rup_cert (1978072290378 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082F00LogPositive.lo = N3.frac (1978072290343) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G035082F00LogPositive.hi = N3.frac (989036145189) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1978072290343 : Int) * 1099511627776 = (1978072290343 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogK : Rat) * L2.lo))) = q11EdgeS004G035082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1978072290378 : Int) * 549755813888 = (989036145189 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082F00LogY * q11EdgeS004G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F00LogY) * q11EdgeS004G035082F00LogP6) / ((1 : Rat) - (q11EdgeS004G035082F00LogY ^ 2))))) + ((q11EdgeS004G035082F00LogUp - q11EdgeS004G035082F00LogDown) / q11EdgeS004G035082F00LogDown)) + ((q11EdgeS004G035082F00LogK : Rat) * L2.hi))) = q11EdgeS004G035082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082F00LogValue : QI := ⟨((1978072290343 : Rat) / 1099511627776), ((989036145189 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082F00LogValue_exact : logI q11EdgeS004G035082F00LogArgument = q11EdgeS004G035082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082F00LogArgument q11EdgeS004G035082F00LogK q11EdgeS004G035082F00LogPositive q11EdgeS004G035082F00LogValue q11EdgeS004G035082F00LogK_exact q11EdgeS004G035082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F00LogArgument = N3.frac (6716635962213400011828505030091943241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (6716635962213400011828505030091943241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6716635962213400011828505030091943240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F00LogPositive.lo = N3.frac (1978072290343) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G035082F00LogPositive.hi = N3.frac (989036145189) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G035082F00LogValue.lo = N3.frac (1978072290343) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G035082F00LogValue.hi = N3.frac (989036145189) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1978072290343 : Int) * 1099511627776 = (1978072290343 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G035082F00LogPositive.lo = q11EdgeS004G035082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (989036145189 : Int) * 549755813888 = (989036145189 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G035082F00LogPositive.hi = q11EdgeS004G035082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082F00AtanMagnitude : Rat := ((338014090072847547 : Rat) / 151065145625000000)
def q11EdgeS004G035082F00AtanReduced : Rat := ((151065145625000000 : Rat) / 338014090072847547)
def q11EdgeS004G035082F00AtanRatio : Rat := ((-35883798822847547 : Rat) / 827093325770695094)
def q11EdgeS004G035082F00AtanDown : Rat := ((-47702783743 : Rat) / 1099511627776)
def q11EdgeS004G035082F00AtanUp : Rat := ((-23851391871 : Rat) / 549755813888)
def q11EdgeS004G035082F00AtanIndex : Nat := 2
theorem q11EdgeS004G035082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082F00AtanArgument = q11EdgeS004G035082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082F00AtanArgument = N3.frac (338014090072847547) (151065145625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt5 : (0 : Int) * 151065145625000000 ≤ (338014090072847547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338014090072847547 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082F00AtanMagnitude = N3.frac (338014090072847547) (151065145625000000) := rfl
  have hInt8 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (338014090072847547 : Int) * 151065145625000000 = (338014090072847547 : Int) * 151065145625000000 := rfl
  have hBridge11 : q11EdgeS004G035082F00AtanArgument = q11EdgeS004G035082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082F00AtanMagnitude = q11EdgeS004G035082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G035082F00AtanMagnitude = N3.frac (338014090072847547) (151065145625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt5 : (1 : Int) * 151065145625000000 < (338014090072847547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186948944447847546 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (151065145625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 151065145625000000 * (338014090072847547 : Int) = (151065145625000000 : Int) * 1 * (338014090072847547 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082F00AtanMagnitude) = N3.frac (151065145625000000) (338014090072847547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082F00AtanReduced = N3.frac (151065145625000000) (338014090072847547) := rfl
  have hInt14 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (151065145625000000 : Int) * 338014090072847547 = (151065145625000000 : Int) * 338014090072847547 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082F00AtanMagnitude) = q11EdgeS004G035082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082F00AtanIndex_exact : atIdx q11EdgeS004G035082F00AtanReduced = q11EdgeS004G035082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G035082F00AtanReduced = N3.frac (151065145625000000) (338014090072847547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (338014090072847547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338014090072847546 rfl
  have hInt12 : (1 : Int) * 338014090072847547 ≤ (151065145625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870507074927152453 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (338014090072847547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338014090072847546 rfl
  have hInt24 : (3 : Int) * 338014090072847547 ≤ (151065145625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194478894781457359 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (338014090072847547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338014090072847546 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (151065145625000000 : Int) * 8 < (5 : Int) * 338014090072847547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481549285364237734 rfl
  have hBridge37 : q11EdgeS004G035082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G035082F00AtanIndex]
theorem q11EdgeS004G035082F00AtanRatio_exact : (q11EdgeS004G035082F00AtanReduced - (q11EdgeS004G035082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082F00AtanReduced * ((q11EdgeS004G035082F00AtanIndex : Rat) / 4)) = q11EdgeS004G035082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G035082F00AtanReduced = N3.frac (151065145625000000) (338014090072847547) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G035082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G035082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (676028180145695094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((151065145625000000 : Int) * 2 - (1 : Int) * 338014090072847547) * (676028180145695094 : Int) = (-35883798822847547 : Int) * 338014090072847547 * 2 := rfl
  have hBridge16 : (q11EdgeS004G035082F00AtanReduced - ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-35883798822847547) (676028180145695094) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151065145625000000 : Int) * (1 : Int) * (338014090072847547 : Int) = (75532572812500000 : Int) * 338014090072847547 * 2 := rfl
  have hBridge22 : (q11EdgeS004G035082F00AtanReduced * ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (75532572812500000) (338014090072847547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 338014090072847547 + (75532572812500000 : Int) * 1) * (338014090072847547 : Int) = (413546662885347547 : Int) * 1 * 338014090072847547 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082F00AtanReduced * ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (413546662885347547) (338014090072847547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (676028180145695094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (338014090072847547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (827093325770695094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (413546662885347547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-35883798822847547 : Int) * 338014090072847547 * (827093325770695094 : Int) = (-35883798822847547 : Int) * 676028180145695094 * (413546662885347547 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082F00AtanReduced - ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F00AtanReduced * ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-35883798822847547) (827093325770695094) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082F00AtanRatio = N3.frac (-35883798822847547) (827093325770695094) := rfl
  have hInt35 : (827093325770695094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (827093325770695094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-35883798822847547 : Int) * 827093325770695094 = (-35883798822847547 : Int) * 827093325770695094 := rfl
  have hBridge38 : ((q11EdgeS004G035082F00AtanReduced - ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F00AtanReduced * ((q11EdgeS004G035082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082F00AtanDown_exact : rdn q11EdgeS004G035082F00AtanRatio = q11EdgeS004G035082F00AtanDown := by
  have hBridge1 : q11EdgeS004G035082F00AtanRatio = N3.frac (-35883798822847547) (827093325770695094) := rfl
  have hInt2 : 0 < (827093325770695094 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-47702783743 : Int) * 827093325770695094 ≤ (-35883798822847547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22497814414391370 rfl
  have hInt4 : (-35883798822847547 : Int) * 1099511627776 < ((-47702783743 : Int)+1) * 827093325770695094 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804595511356303723 rfl
  have hBridge5 : (rdn q11EdgeS004G035082F00AtanRatio) = N3.frac (-47702783743) 1099511627776 := root129_rdn_cert (-47702783743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47702783743 : Int) * 1099511627776 = (-47702783743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082F00AtanRatio) = q11EdgeS004G035082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082F00AtanUp_exact : rup q11EdgeS004G035082F00AtanRatio = q11EdgeS004G035082F00AtanUp := by
  have hBridge1 : q11EdgeS004G035082F00AtanRatio = N3.frac (-35883798822847547) (827093325770695094) := rfl
  have hInt2 : 0 < (827093325770695094 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-47702783742 : Int)-1) * 827093325770695094 < (-35883798822847547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22497814414391369 rfl
  have hInt4 : (-35883798822847547 : Int) * 1099511627776 ≤ (-47702783742 : Int) * 827093325770695094 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 804595511356303724 rfl
  have hBridge5 : (rup q11EdgeS004G035082F00AtanRatio) = N3.frac (-47702783742) 1099511627776 := root129_rup_cert (-47702783742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F00AtanUp = N3.frac (-23851391871) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47702783742 : Int) * 549755813888 = (-23851391871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082F00AtanRatio) = q11EdgeS004G035082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082F00AtanH0 : Rat := ((8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G035082F00AtanH1 : Rat := ((2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G035082F00AtanH2 : Rat := ((1222781186821224931740870385987810435695522940524321953297064988257619414213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G035082F00AtanH3 : Rat := ((144477163021818366608646176610499717566254561483839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G035082F00AtanH4 : Rat := ((13277704015569438095957495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F00AtanP1 : Rat := ((2275555576831425090049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082F00AtanP2 : Rat := ((5178153183248599776065875806810987758822401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082F00AtanP3 : Rat := ((11783175353828747491289038102680974000289933814159527445623387649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082F00AtanP4 : Rat := ((26813270389187606932519005902102022283078905423991746405959171698420192851010259404801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082F00AtanP5 : Rat := ((61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082F00AtanP6 : Rat := ((138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082F00AtanH6_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 6 0 = q11EdgeS004G035082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082F00AtanH5_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 5 1 = q11EdgeS004G035082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2275555576831425090049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH6)) = q11EdgeS004G035082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F00AtanDown ^ 2) 5 0 q11EdgeS004G035082F00AtanH6 q11EdgeS004G035082F00AtanH5 q11EdgeS004G035082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d748fde0af4479a : q11EdgeS004G035082F00AtanH4 = N3.frac (13277704015569438095957495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanH4_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 4 2 = q11EdgeS004G035082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH4 = N3.frac (13277704015569438095957495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d748fde0af4479a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2275555576831425090049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2275555576831425090049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH5) = N3.frac (-2275555576831425090049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2275555576831425090049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277704015569438095957495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH5)) = N3.frac (13277704015569438095957495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277704015569438095957495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277704015569438095957495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH5)) = q11EdgeS004G035082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F00AtanDown ^ 2) 4 1 q11EdgeS004G035082F00AtanH5 q11EdgeS004G035082F00AtanH4 q11EdgeS004G035082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51fdc301f32759d4 : q11EdgeS004G035082F00AtanH3 = N3.frac (144477163021818366608646176610499717566254561483839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanH3_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 3 3 = q11EdgeS004G035082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH3 = N3.frac (144477163021818366608646176610499717566254561483839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51fdc301f32759d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F00AtanH4 = N3.frac (13277704015569438095957495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d748fde0af4479a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2275555576831425090049 : Int) * (13277704015569438095957495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-30214153420146041931231689773185911383251467255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH4) = N3.frac (-30214153420146041931231689773185911383251467255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-30214153420146041931231689773185911383251467255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144477163021818366608646176610499717566254561483839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH4)) = N3.frac (144477163021818366608646176610499717566254561483839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144477163021818366608646176610499717566254561483839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144477163021818366608646176610499717566254561483839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH4)) = q11EdgeS004G035082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F00AtanDown ^ 2) 3 2 q11EdgeS004G035082F00AtanH4 q11EdgeS004G035082F00AtanH3 q11EdgeS004G035082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f9931b670ac39b0 : q11EdgeS004G035082F00AtanH2 = N3.frac (1222781186821224931740870385987810435695522940524321953297064988257619414213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanH2_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 2 4 = q11EdgeS004G035082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH2 = N3.frac (1222781186821224931740870385987810435695522940524321953297064988257619414213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f9931b670ac39b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F00AtanH3 = N3.frac (144477163021818366608646176610499717566254561483839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51fdc301f32759d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2275555576831425090049 : Int) * (144477163021818366608646176610499717566254561483839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-328765814039081732070956405406419154584680002096396936241621847633218111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH3) = N3.frac (-328765814039081732070956405406419154584680002096396936241621847633218111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-328765814039081732070956405406419154584680002096396936241621847633218111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222781186821224931740870385987810435695522940524321953297064988257619414213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH3)) = N3.frac (1222781186821224931740870385987810435695522940524321953297064988257619414213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222781186821224931740870385987810435695522940524321953297064988257619414213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222781186821224931740870385987810435695522940524321953297064988257619414213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH3)) = q11EdgeS004G035082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F00AtanDown ^ 2) 2 3 q11EdgeS004G035082F00AtanH3 q11EdgeS004G035082F00AtanH2 q11EdgeS004G035082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_300ac4cc54c214d3 : q11EdgeS004G035082F00AtanH1 = N3.frac (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanH1_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 1 5 = q11EdgeS004G035082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH1 = N3.frac (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_300ac4cc54c214d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F00AtanH2 = N3.frac (1222781186821224931740870385987810435695522940524321953297064988257619414213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f9931b670ac39b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2275555576831425090049 : Int) * (1222781186821224931740870385987810435695522940524321953297064988257619414213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2782506548915587066936217024864971343981489344860529269215927469758680212807742150760414155466437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH2) = N3.frac (-2782506548915587066936217024864971343981489344860529269215927469758680212807742150760414155466437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2782506548915587066936217024864971343981489344860529269215927469758680212807742150760414155466437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH2)) = N3.frac (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH2)) = q11EdgeS004G035082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F00AtanDown ^ 2) 1 4 q11EdgeS004G035082F00AtanH2 q11EdgeS004G035082F00AtanH1 q11EdgeS004G035082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ef456911d9a0101 : q11EdgeS004G035082F00AtanH0 = N3.frac (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanH0_exact : hsum (-q11EdgeS004G035082F00AtanDown ^ 2) 0 6 = q11EdgeS004G035082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge8 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (-2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F00AtanH0 = N3.frac (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ef456911d9a0101
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F00AtanH1 = N3.frac (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_300ac4cc54c214d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2275555576831425090049 : Int) * (2464282519939735558099313853600967721022142233977073420019617129564905103063832093125760796256278843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5607611831137062749245436875781699068583245970356002994294304084207828832482761928945062472985277070108489147122928533307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH1) = N3.frac (-5607611831137062749245436875781699068583245970356002994294304084207828832482761928945062472985277070108489147122928533307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5607611831137062749245436875781699068583245970356002994294304084207828832482761928945062472985277070108489147122928533307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH1)) = N3.frac (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F00AtanDown ^ 2)) * q11EdgeS004G035082F00AtanH1)) = q11EdgeS004G035082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F00AtanDown ^ 2) 0 5 q11EdgeS004G035082F00AtanH1 q11EdgeS004G035082F00AtanH0 q11EdgeS004G035082F00AtanH1_exact hBridge33
theorem q11EdgeS004G035082F00AtanP0_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f4f33fb81a46506d : q11EdgeS004G035082F00AtanP1 = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanP1_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP1 = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f4f33fb81a46506d
  have hBridge2 : q11EdgeS004G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge10 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2275555576831425090049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00AtanP0 * (q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2275555576831425090049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2275555576831425090049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F00AtanP0 * (q11EdgeS004G035082F00AtanDown ^ 2)) = q11EdgeS004G035082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00AtanDown ^ 2) 0 q11EdgeS004G035082F00AtanP0 q11EdgeS004G035082F00AtanP1 q11EdgeS004G035082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5e042f357b430ab : q11EdgeS004G035082F00AtanP2 = N3.frac (5178153183248599776065875806810987758822401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanP2_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP2 = N3.frac (5178153183248599776065875806810987758822401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5e042f357b430ab
  have hBridge2 : q11EdgeS004G035082F00AtanP1 = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f4f33fb81a46506d
  have hBridge3 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge10 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2275555576831425090049 : Int) * (2275555576831425090049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5178153183248599776065875806810987758822401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00AtanP1 * (q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (5178153183248599776065875806810987758822401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5178153183248599776065875806810987758822401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5178153183248599776065875806810987758822401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F00AtanP1 * (q11EdgeS004G035082F00AtanDown ^ 2)) = q11EdgeS004G035082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00AtanDown ^ 2) 1 q11EdgeS004G035082F00AtanP1 q11EdgeS004G035082F00AtanP2 q11EdgeS004G035082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f243f3768596091a : q11EdgeS004G035082F00AtanP3 = N3.frac (11783175353828747491289038102680974000289933814159527445623387649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanP3_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP3 = N3.frac (11783175353828747491289038102680974000289933814159527445623387649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f243f3768596091a
  have hBridge2 : q11EdgeS004G035082F00AtanP2 = N3.frac (5178153183248599776065875806810987758822401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5e042f357b430ab
  have hBridge3 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge10 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5178153183248599776065875806810987758822401 : Int) * (2275555576831425090049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11783175353828747491289038102680974000289933814159527445623387649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00AtanP2 * (q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (11783175353828747491289038102680974000289933814159527445623387649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11783175353828747491289038102680974000289933814159527445623387649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11783175353828747491289038102680974000289933814159527445623387649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F00AtanP2 * (q11EdgeS004G035082F00AtanDown ^ 2)) = q11EdgeS004G035082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00AtanDown ^ 2) 2 q11EdgeS004G035082F00AtanP2 q11EdgeS004G035082F00AtanP3 q11EdgeS004G035082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a7deb873edbae4b : q11EdgeS004G035082F00AtanP4 = N3.frac (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanP4_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP4 = N3.frac (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a7deb873edbae4b
  have hBridge2 : q11EdgeS004G035082F00AtanP3 = N3.frac (11783175353828747491289038102680974000289933814159527445623387649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f243f3768596091a
  have hBridge3 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge10 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11783175353828747491289038102680974000289933814159527445623387649 : Int) * (2275555576831425090049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00AtanP3 * (q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F00AtanP3 * (q11EdgeS004G035082F00AtanDown ^ 2)) = q11EdgeS004G035082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00AtanDown ^ 2) 3 q11EdgeS004G035082F00AtanP3 q11EdgeS004G035082F00AtanP4 q11EdgeS004G035082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e43393280c335a6 : q11EdgeS004G035082F00AtanP5 = N3.frac (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanP5_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP5 = N3.frac (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e43393280c335a6
  have hBridge2 : q11EdgeS004G035082F00AtanP4 = N3.frac (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a7deb873edbae4b
  have hBridge3 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge10 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26813270389187606932519005902102022283078905423991746405959171698420192851010259404801 : Int) * (2275555576831425090049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00AtanP4 * (q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F00AtanP4 * (q11EdgeS004G035082F00AtanDown ^ 2)) = q11EdgeS004G035082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00AtanDown ^ 2) 4 q11EdgeS004G035082F00AtanP4 q11EdgeS004G035082F00AtanP5 q11EdgeS004G035082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2619a74579931b0 : q11EdgeS004G035082F00AtanP6 = N3.frac (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanP6_exact : (q11EdgeS004G035082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G035082F00AtanP6 = N3.frac (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2619a74579931b0
  have hBridge2 : q11EdgeS004G035082F00AtanP5 = N3.frac (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e43393280c335a6
  have hBridge3 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47702783743 : Int) * (-47702783743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2275555576831425090049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F00AtanDown ^ 2) = (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanDown) := pow_two q11EdgeS004G035082F00AtanDown
  have hBridge10 : (q11EdgeS004G035082F00AtanDown ^ 2) = N3.frac (2275555576831425090049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61015086967204774813228370976329598075695590040634946223173045067288836672688194133992507686635520567925249 : Int) * (2275555576831425090049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F00AtanP5 * (q11EdgeS004G035082F00AtanDown ^ 2)) = N3.frac (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F00AtanP5 * (q11EdgeS004G035082F00AtanDown ^ 2)) = q11EdgeS004G035082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F00AtanDown ^ 2) 5 q11EdgeS004G035082F00AtanP5 q11EdgeS004G035082F00AtanP6 q11EdgeS004G035082F00AtanP5_exact hBridge19
def q11EdgeS004G035082F00AtanSeries : QI := ⟨((-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967 : Rat) / (45045 * 2 ^ 520)), ((-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G035082F00AtanShifted : QI := ⟨((6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G035082F00AtanPositive : QI := ⟨((3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901 : Rat) / (859165191650390625 * 2 ^ 520)), ((16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G035082F00AtanValue : QI := ⟨((632497888073 : Rat) / 549755813888), ((316248944037 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1d039eca317add6a : q11EdgeS004G035082F00AtanSeries.lo = N3.frac (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc7f7e575129a07e : q11EdgeS004G035082F00AtanSeries.hi = N3.frac (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanSeries_exact : atser q11EdgeS004G035082F00AtanRatio = q11EdgeS004G035082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082F00AtanRatio q11EdgeS004G035082F00AtanDown q11EdgeS004G035082F00AtanUp q11EdgeS004G035082F00AtanH0 q11EdgeS004G035082F00AtanP6 q11EdgeS004G035082F00AtanSeries
    q11EdgeS004G035082F00AtanDown_exact q11EdgeS004G035082F00AtanUp_exact q11EdgeS004G035082F00AtanH0_exact q11EdgeS004G035082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F00AtanDown = N3.frac (-47702783743) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F00AtanUp = N3.frac (-23851391871) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G035082F00AtanH0 = N3.frac (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ef456911d9a0101
  have hBridge7 : q11EdgeS004G035082F00AtanP6 = N3.frac (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2619a74579931b0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-47702783743 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47702783742 rfl
  have hBridge11 : q11EdgeS004G035082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-47702783743 : Int) * (8941888215740001200408514494114654445483847326182903468963940366329136181455871977462776086642692308855296001738447136014533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-426552959809525405977647770168632407260089552000531825843831359560146982023986267838400577493548182120613549051181695777938974604137019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanH0) = N3.frac (-426552959809525405977647770168632407260089552000531825843831359560146982023986267838400577493548182120613549051181695777938974604137019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G035082F00AtanDown) = N3.frac (47702783743) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-47702783743) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (47702783743 : Int) * (138843221419077228636121974345494546410384384123166101526448660848506328938669063365859377355300233783257249475167665770925747201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) = N3.frac (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) / (13 : Rat)) = N3.frac (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-426552959809525405977647770168632407260089552000531825843831359560146982023986267838400577493548182120613549051181695777938974604137019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanH0) - (((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) / (13 : Rat))) = N3.frac (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-426552959809525405977647770168632407260089552000531825843831359560146982023986267838400577493548182120613549051181695777938974604137019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6623208165535706612244693380373320313800443205331635217584562663248248293928153039985953567328518327000063305850923408936574295639990553343 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6703721525108094205078111334807667121244803432755623294039546796413863475312893527865257254059121567507708863941254571353433845486651151864470460518396536547977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanH0) + (((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) / (13 : Rat))) = N3.frac (-6703721525108094205078111334807667121244803432755623294039546796413863475312893527865257254059121567507708863941254571353433845486651151864470460518396536547977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23851391871 : Int) * 1099511627776 - (-47702783743 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G035082F00AtanUp - q11EdgeS004G035082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6703721525108094205078111334807667121244803432755623294039546796413863475312893527865257254059121567507708863941254571353433845486651151864470460518396536547977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanH0) + (((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F00AtanUp - q11EdgeS004G035082F00AtanDown)) = N3.frac (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G035082F00AtanSeries.lo = N3.frac (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d039eca317add6a
  have hBridge53 : q11EdgeS004G035082F00AtanSeries.hi = N3.frac (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc7f7e575129a07e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanH0) - (((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) / (13 : Rat))) = q11EdgeS004G035082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G035082F00AtanDown * q11EdgeS004G035082F00AtanH0) + (((-q11EdgeS004G035082F00AtanDown) * q11EdgeS004G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F00AtanUp - q11EdgeS004G035082F00AtanDown)) = q11EdgeS004G035082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_27bba2a6104d3684 : q11EdgeS004G035082F00AtanShifted.lo = N3.frac (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7d3169895145762 : q11EdgeS004G035082F00AtanShifted.hi = N3.frac (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanShifted_exact : atanS q11EdgeS004G035082F00AtanReduced = q11EdgeS004G035082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082F00AtanReduced q11EdgeS004G035082F00AtanRatio q11EdgeS004G035082F00AtanIndex q11EdgeS004G035082F00AtanSeries q11EdgeS004G035082F00AtanShifted
    q11EdgeS004G035082F00AtanIndex_exact q11EdgeS004G035082F00AtanRatio_exact q11EdgeS004G035082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082F00AtanSeries.lo = N3.frac (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d039eca317add6a
  have hBridge9 : q11EdgeS004G035082F00AtanSeries.hi = N3.frac (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc7f7e575129a07e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6703721525108094250976943921970113944100528558742733068676618209362095533173912784175617930981222134610367085527886577463872555033550375794930329303531071214967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G035082F00AtanSeries.lo) = N3.frac (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6703721524967475041629127464745083074028770256513177690703203170923412750066568657890120911700802379095213868100360167241070084158325697799996919706774695570057 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G035082F00AtanSeries.hi) = N3.frac (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082F00AtanShifted.lo = N3.frac (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27bba2a6104d3684
  have hBridge21 : q11EdgeS004G035082F00AtanShifted.hi = N3.frac (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7d3169895145762
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G035082F00AtanSeries.lo) = q11EdgeS004G035082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G035082F00AtanSeries.hi) = q11EdgeS004G035082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_82fe5ae85ee4b2b1 : q11EdgeS004G035082F00AtanPositive.lo = N3.frac (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6c535d51dda3b9b : q11EdgeS004G035082F00AtanPositive.hi = N3.frac (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F00AtanPositive_exact : atanP q11EdgeS004G035082F00AtanMagnitude = q11EdgeS004G035082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082F00AtanMagnitude q11EdgeS004G035082F00AtanReduced q11EdgeS004G035082F00AtanShifted q11EdgeS004G035082F00AtanPositive
    q11EdgeS004G035082F00AtanReduced_exact q11EdgeS004G035082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F00AtanMagnitude = N3.frac (338014090072847547) (151065145625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt7 : (1 : Int) * 151065145625000000 < (338014090072847547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186948944447847546 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082F00AtanShifted.lo = N3.frac (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27bba2a6104d3684
  have hBridge24 : q11EdgeS004G035082F00AtanShifted.hi = N3.frac (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7d3169895145762
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1239432344710851944689739973819385491359888761119814117492557890078581451345141238637108213616256949513982390126890094625532554729945629903515243725938365866540108860941501531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F00AtanShifted.hi) = N3.frac (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6197161723540849230599118259130141784861745616533436236046262093769623834332819942733022279206802262375793110709225785509666688764270223185095359867763271578643737878450694713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F00AtanShifted.lo) = N3.frac (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082F00AtanPositive.lo = N3.frac (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fe5ae85ee4b2b1
  have hBridge46 : q11EdgeS004G035082F00AtanPositive.hi = N3.frac (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6c535d51dda3b9b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F00AtanShifted.hi) = q11EdgeS004G035082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F00AtanShifted.lo) = q11EdgeS004G035082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082F00AtanValue_exact : atanI q11EdgeS004G035082F00AtanArgument = q11EdgeS004G035082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082F00AtanArgument q11EdgeS004G035082F00AtanMagnitude q11EdgeS004G035082F00AtanPositive q11EdgeS004G035082F00AtanValue
    q11EdgeS004G035082F00AtanMagnitude_exact q11EdgeS004G035082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F00AtanArgument = N3.frac (338014090072847547) (151065145625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151065145625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151065145624999999 rfl
  have hInt7 : (0 : Int) * 151065145625000000 ≤ (338014090072847547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338014090072847547 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F00AtanPositive.lo = N3.frac (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fe5ae85ee4b2b1
  have hBridge10 : q11EdgeS004G035082F00AtanPositive.hi = N3.frac (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6c535d51dda3b9b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1264995776146 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2035094458583660154905620029897696762880615060944887910978655116213765639848622948155739539043732475982008055096697298031002607098421479099984598259683766714081172486331826176 rfl
  have hInt13 : (3392842250981247441304853751753694200025997801666571194084998575255941979491799091884612975923720520783352975072680524256513288362000789177905510669784622962156875085487700901 : Int) * 1099511627776 < ((1264995776146 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 913903140069974055789262567974287313351357758335309157866842077304041297332348358338598487132674579195225758633821569941201219323766671501759072245585071685918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G035082F00AtanPositive.lo) = N3.frac (1264995776146) 1099511627776 := root129_rdn_cert (1264995776146 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1264995776148 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10175477203033443166268259032341306182892262569445662158330534085687737658516497891452192257132527214416351076362154481693688484698655977969521523751655969405000089241839992831 rfl
  have hInt17 : (16964211254919647699447575308701597527335059262345289923747319553384998246573019139713528841922609371773242165943037485279993372038724843921313507771406376329884773616327038407 : Int) * 1099511627776 ≤ (1264995776148 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4569510790234727887206153957018614198267601526955323185896951881901297027388358641019497873749508061469817992290439858167330647412284775039196828774688222594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G035082F00AtanPositive.hi) = N3.frac (1264995776148) 1099511627776 := root129_rup_cert (1264995776148 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082F00AtanValue.lo = N3.frac (632497888073) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G035082F00AtanValue.hi = N3.frac (316248944037) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264995776146 : Int) * 549755813888 = (632497888073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082F00AtanPositive.lo) = q11EdgeS004G035082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1264995776148 : Int) * 274877906944 = (316248944037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082F00AtanPositive.hi) = q11EdgeS004G035082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082F00 : EV := ⟨⟨((1020958072835 : Rat) / 1099511627776), ((1020958072877 : Rat) / 1099511627776)⟩, ⟨((1978072290343 : Rat) / 2199023255552), ((989036145189 : Rat) / 1099511627776)⟩, ⟨((632497888073 : Rat) / 549755813888), ((316248944037 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G035082F00AtU_exact : edge q11EdgeS004G035082F00U q11EdgeS004G035082Y = q11EdgeS004G035082F00 := by
  refine q11Edge082_exact q11EdgeS004G035082F00U q11EdgeS004G035082Y q11EdgeS004G035082F00LogArgument q11EdgeS004G035082F00AtanArgument q11EdgeS004G035082F00LogValue q11EdgeS004G035082F00AtanValue q11EdgeS004G035082F00
    q11EdgeS004G035082F00LogArgument_exact q11EdgeS004G035082F00AtanArgument_exact q11EdgeS004G035082F00LogValue_exact q11EdgeS004G035082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F00U = N3.frac (2366098630509932829) (1054187765894605000) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (1054187765894605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054187765894604999 rfl
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (2366098630509932829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2366098630509932829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082F00LogValue.lo = N3.frac (1978072290343) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G035082F00LogValue.hi = N3.frac (989036145189) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1978072290343 : Int) * (2199023255552 : Int) = (1978072290343 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) = N3.frac (1978072290343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (989036145189 : Int) * (1099511627776 : Int) = (989036145189 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) = N3.frac (989036145189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082F00AtanValue.lo = N3.frac (632497888073) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G035082F00AtanValue.hi = N3.frac (316248944037) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1978072290343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-220950965209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) - (1 : Rat)) = N3.frac (-220950965209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2366098630509932829 : Int) * (-220950965209 : Int) * (2318183412920643920813096960000 : Int) = (-522791776190862714429305946261 : Int) * 1054187765894605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) - (1 : Rat))) = N3.frac (-522791776190862714429305946261) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (632497888073 : Int) * (14488646330754024505081856 : Int) = (16720967474619221735359375 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.lo) = N3.frac (16720967474619221735359375) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2318183412920643920813096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-522791776190862714429305946261 : Int) * 14488646330754024505081856 + (16720967474619221735359375 : Int) * 2318183412920643920813096960000) * (2318183412920643920813096960000 : Int) = (2152563019748212763228194053739 : Int) * 2318183412920643920813096960000 * 14488646330754024505081856 := rfl
  have hBridge57 : ((q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.lo)) = N3.frac (2152563019748212763228194053739) (2318183412920643920813096960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((989036145189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-110475482587 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) - (1 : Rat)) = N3.frac (-110475482587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2366098630509932829 : Int) * (-110475482587 : Int) * (1159091706460321960406548480000 : Int) = (-261395888054024631180729148623 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) - (1 : Rat))) = N3.frac (-261395888054024631180729148623) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (7244323165377012252540928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (316248944037 : Int) * (7244323165377012252540928 : Int) = (8360483737322829067921875 : Int) * 210837553178921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.hi) = N3.frac (8360483737322829067921875) (7244323165377012252540928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (7244323165377012252540928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-261395888054024631180729148623 : Int) * 7244323165377012252540928 + (8360483737322829067921875 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (1076281509917628019686770851377 : Int) * 1159091706460321960406548480000 * 7244323165377012252540928 := rfl
  have hBridge77 : ((q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.hi)) = N3.frac (1076281509917628019686770851377) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2318183412920643920813096960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1020958072835 : Int) * 2318183412920643920813096960000 ≤ (2152563019748212763228194053739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255792783212702053774827454464 rfl
  have hInt80 : (2152563019748212763228194053739 : Int) * 1099511627776 < ((1020958072835 : Int)+1) * 2318183412920643920813096960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2062390629707941867038269505535 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.lo))) = N3.frac (1020958072835) 1099511627776 := root129_rdn_cert (1020958072835 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1020958072877 : Int)-1) * 1159091706460321960406548480000 < (1076281509917628019686770851377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457683547496682819167612567551 rfl
  have hInt84 : (1076281509917628019686770851377 : Int) * 1099511627776 ≤ (1020958072877 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 701408158963639141238935912448 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.hi))) = N3.frac (1020958072877) 1099511627776 := root129_rup_cert (1020958072877 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082F00.g.lo = N3.frac (1020958072835) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1020958072835 : Int) * 1099511627776 = (1020958072835 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.lo))) = q11EdgeS004G035082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082F00.g.hi = N3.frac (1020958072877) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1020958072877 : Int) * 1099511627776 = (1020958072877 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F00AtanValue.hi))) = q11EdgeS004G035082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082F00.l.lo = N3.frac (1978072290343) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1978072290343 : Int) * 2199023255552 = (1978072290343 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.lo) = q11EdgeS004G035082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082F00.l.hi = N3.frac (989036145189) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (989036145189 : Int) * 1099511627776 = (989036145189 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F00LogValue.hi) = q11EdgeS004G035082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082F00.a.lo = N3.frac (632497888073) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (632497888073 : Int) * 549755813888 = (632497888073 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G035082F00AtanValue.lo = q11EdgeS004G035082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082F00.a.hi = N3.frac (316248944037) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (316248944037 : Int) * 274877906944 = (316248944037 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G035082F00AtanValue.hi = q11EdgeS004G035082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082F00_exact : edge (q11EdgeS004G035082X + frequencyEdge 0) q11EdgeS004G035082Y = q11EdgeS004G035082F00 := by
  rw [q11EdgeS004G035082F00U_exact]
  exact q11EdgeS004G035082F00AtU_exact

end Li2Lean.P0.Q11Data
end
