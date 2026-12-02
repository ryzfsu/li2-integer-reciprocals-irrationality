/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082P00U : Rat := ((10779112946596275329271 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082P00LogArgument : Rat := ((116378431297219473962328941953029239469391441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082P00AtanArgument : Rat := ((10779112946596275329271 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082P00U_exact : q11EdgeS001G009082X - pinnedEdge 0 = q11EdgeS001G009082P00U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (8 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (10779112946596275329271 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 0) = N3.frac (10779112946596275329271) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P00U = N3.frac (10779112946596275329271) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10779112946596275329271 : Int) * 5007214026496063645000 = (10779112946596275329271 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 0) = q11EdgeS001G009082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P00LogArgument_exact : q11EdgeS001G009082P00U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P00LogArgument := by
  have hBridge1 : q11EdgeS001G009082P00U = N3.frac (10779112946596275329271) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10779112946596275329271 : Int) * (10779112946596275329271 : Int) * (25072192307138922358311448679890686025000000 : Int) = (116189275915479437158606441953029239469391441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082P00U * q11EdgeS001G009082P00U) = N3.frac (116189275915479437158606441953029239469391441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00U ^ 2) = (q11EdgeS001G009082P00U * q11EdgeS001G009082P00U) := pow_two q11EdgeS001G009082P00U
  have hBridge8 : (q11EdgeS001G009082P00U ^ 2) = N3.frac (116189275915479437158606441953029239469391441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116189275915479437158606441953029239469391441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (116378431297219473962328941953029239469391441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P00U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (116378431297219473962328941953029239469391441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P00LogArgument = N3.frac (116378431297219473962328941953029239469391441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116378431297219473962328941953029239469391441 : Int) * 25072192307138922358311448679890686025000000 = (116378431297219473962328941953029239469391441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P00U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P00AtanArgument_exact : q11EdgeS001G009082P00U / q11EdgeS001G009082Y = q11EdgeS001G009082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P00U = N3.frac (10779112946596275329271) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10779112946596275329271 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (10779112946596275329271 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P00U / q11EdgeS001G009082Y) = N3.frac (10779112946596275329271) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P00AtanArgument = N3.frac (10779112946596275329271) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10779112946596275329271 : Int) * 434919971650000000000 = (10779112946596275329271 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P00U / q11EdgeS001G009082Y) = q11EdgeS001G009082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P00LogK : Int := 2
def q11EdgeS001G009082P00LogDown : Rat := ((1275909949019 : Rat) / 1099511627776)
def q11EdgeS001G009082P00LogUp : Rat := ((318977487255 : Rat) / 274877906944)
def q11EdgeS001G009082P00LogY : Rat := ((176398321243 : Rat) / 2375421576795)
theorem q11EdgeS001G009082P00LogK_exact : logRed q11EdgeS001G009082P00LogArgument = q11EdgeS001G009082P00LogK := by
  have hBridge1 : q11EdgeS001G009082P00LogArgument = N3.frac (116378431297219473962328941953029239469391441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10048179217513795652656470500445492278458161 : Int) * 116378431297219473962328941953029239469391441 + (-46640968623817213881913546917984322238151218 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P00LogArgument.num = (116378431297219473962328941953029239469391441 : Int) ∧ q11EdgeS001G009082P00LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (10048179217513795652656470500445492278458161) (-46640968623817213881913546917984322238151218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116378431297219473962328941953029239469391441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116378431297219473962328941953029239469391441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116378431297219473962328941953029239469391441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116378431297219473962328941953029239469391441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (116378431297219473962328941953029239469391441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P00LogArgument / pow2z (2 : Int)) = N3.frac (116378431297219473962328941953029239469391441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100288769228555689433245794719562744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100288769228555689433245794719562744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116378431297219473962328941953029239469391441 : Int) * 3 ≤ (4 : Int) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52019783022564335845996353019163257991825677 rfl
  have hBridge42 : (q11EdgeS001G009082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100288769228555689433245794719562744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100288769228555689433245794719562744099999999 rfl
  have hInt45 : (2 : Int) * 100288769228555689433245794719562744100000000 ≤ (116378431297219473962328941953029239469391441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148557755434547043020495236419962230208174323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116378431297219473962328941953029239469391441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G009082P00LogDown_exact : rdn (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK) = q11EdgeS001G009082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogArgument = N3.frac (116378431297219473962328941953029239469391441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116378431297219473962328941953029239469391441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (116378431297219473962328941953029239469391441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK) = N3.frac (116378431297219473962328941953029239469391441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100288769228555689433245794719562744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275909949019 : Int) * 100288769228555689433245794719562744100000000 ≤ (116378431297219473962328941953029239469391441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38421415271704526397555396511146784132265216 rfl
  have hInt18 : (116378431297219473962328941953029239469391441 : Int) * 1099511627776 < ((1275909949019 : Int)+1) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61867353956851163035690398208415959967734783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK)) = N3.frac (1275909949019) 1099511627776 := root129_rdn_cert (1275909949019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P00LogDown = N3.frac (1275909949019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275909949019 : Int) * 1099511627776 = (1275909949019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK)) = q11EdgeS001G009082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P00LogUp_exact : rup (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK) = q11EdgeS001G009082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogArgument = N3.frac (116378431297219473962328941953029239469391441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116378431297219473962328941953029239469391441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (116378431297219473962328941953029239469391441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK) = N3.frac (116378431297219473962328941953029239469391441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100288769228555689433245794719562744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275909949020 : Int)-1) * 100288769228555689433245794719562744100000000 < (116378431297219473962328941953029239469391441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38421415271704526397555396511146784132265215 rfl
  have hInt18 : (116378431297219473962328941953029239469391441 : Int) * 1099511627776 ≤ (1275909949020 : Int) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61867353956851163035690398208415959967734784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK)) = N3.frac (1275909949020) 1099511627776 := root129_rup_cert (1275909949020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P00LogUp = N3.frac (318977487255) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275909949020 : Int) * 274877906944 = (318977487255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P00LogArgument / pow2z q11EdgeS001G009082P00LogK)) = q11EdgeS001G009082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P00LogY_exact : logCoordinate q11EdgeS001G009082P00LogDown = q11EdgeS001G009082P00LogY := by
  have hBridge1 : q11EdgeS001G009082P00LogDown = N3.frac (1275909949019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1275909949019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176398321243 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P00LogDown - (1 : Rat)) = N3.frac (176398321243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1275909949019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2375421576795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P00LogDown + (1 : Rat)) = N3.frac (2375421576795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176398321243 : Int) * 1099511627776 * (2375421576795 : Int) = (176398321243 : Int) * 1099511627776 * (2375421576795 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P00LogDown - (1 : Rat)) / (q11EdgeS001G009082P00LogDown + (1 : Rat))) = N3.frac (176398321243) (2375421576795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P00LogDown = ((q11EdgeS001G009082P00LogDown - (1 : Rat)) / (q11EdgeS001G009082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P00LogDown = N3.frac (176398321243) (2375421576795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt23 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176398321243 : Int) * 2375421576795 = (176398321243 : Int) * 2375421576795 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P00LogDown = q11EdgeS001G009082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P00LogH0 : Rat := ((441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068 : Rat) / 440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125)
def q11EdgeS001G009082P00LogH1 : Rat := ((26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407 : Rat) / 78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125)
def q11EdgeS001G009082P00LogH2 : Rat := ((2777662938222337143617458963049208234548425892197559226310423779100445798368 : Rat) / 13833590232094430994087151147831741273236192872512711788529066071880496203125)
def q11EdgeS001G009082P00LogH3 : Rat := ((351740662529640780503993408916376056903764661777607 : Rat) / 2451622018543628765856145019555233443087287885248125)
def q11EdgeS001G009082P00LogH4 : Rat := ((6927661294685758059197524 : Rat) / 62068904342535684907192275)
def q11EdgeS001G009082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P00LogP1 : Rat := ((31116367737348625065049 : Rat) / 5642627667503244082472025)
def q11EdgeS001G009082P00LogP2 : Rat := ((968228341165910392621921999284206419481372401 : Rat) / 31839246994073100855274610643574460299834907600625)
def q11EdgeS001G009082P00LogP3 : Rat := ((30127749117441511773635027412586740411462325045388663371142418312649 : Rat) / 179657016001226376546586378543269367184885621720944308941935923011435015625)
def q11EdgeS001G009082P00LogP4 : Rat := ((937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801 : Rat) / 1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625)
def q11EdgeS001G009082P00LogP5 : Rat := ((29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249 : Rat) / 5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625)
def q11EdgeS001G009082P00LogP6 : Rat := ((907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201 : Rat) / 32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625)
theorem q11EdgeS001G009082P00LogH6_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 6 0 = q11EdgeS001G009082P00LogH6 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P00LogH5_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 5 1 = q11EdgeS001G009082P00LogH5 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31116367737348625065049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5642627667503244082472025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH6)) = q11EdgeS001G009082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 5 0 q11EdgeS001G009082P00LogH6 q11EdgeS001G009082P00LogH5 q11EdgeS001G009082P00LogH6_exact hBridge32
theorem q11EdgeS001G009082P00LogH4_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 4 2 = q11EdgeS001G009082P00LogH4 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH4 = N3.frac (6927661294685758059197524) (62068904342535684907192275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62068904342535684907192275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31116367737348625065049 : Int) * (1 : Int) * (62068904342535684907192275 : Int) = (31116367737348625065049 : Int) * 5642627667503244082472025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH5) = N3.frac (31116367737348625065049) (62068904342535684907192275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62068904342535684907192275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62068904342535684907192275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62068904342535684907192275 + (31116367737348625065049 : Int) * 9) * (62068904342535684907192275 : Int) = (6927661294685758059197524 : Int) * 9 * 62068904342535684907192275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH5)) = N3.frac (6927661294685758059197524) (62068904342535684907192275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62068904342535684907192275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62068904342535684907192275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6927661294685758059197524 : Int) * 62068904342535684907192275 = (6927661294685758059197524 : Int) * 62068904342535684907192275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH5)) = q11EdgeS001G009082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 4 1 q11EdgeS001G009082P00LogH5 q11EdgeS001G009082P00LogH4 q11EdgeS001G009082P00LogH5_exact hBridge32
theorem q11EdgeS001G009082P00LogH3_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 3 3 = q11EdgeS001G009082P00LogH3 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH3 = N3.frac (351740662529640780503993408916376056903764661777607) (2451622018543628765856145019555233443087287885248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P00LogH4 = N3.frac (6927661294685758059197524) (62068904342535684907192275) := rfl
  have hInt19 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62068904342535684907192275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350231716934804109408020717079319063298183983606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31116367737348625065049 : Int) * (6927661294685758059197524 : Int) * (350231716934804109408020717079319063298183983606875 : Int) = (215563656405238727996098833865284800797239738676 : Int) * 5642627667503244082472025 * 62068904342535684907192275 := rfl
  have hBridge23 : ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH4) = N3.frac (215563656405238727996098833865284800797239738676) (350231716934804109408020717079319063298183983606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350231716934804109408020717079319063298183983606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2451622018543628765856145019555233443087287885248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350231716934804109408020717079319063298183983606875 + (215563656405238727996098833865284800797239738676 : Int) * 7) * (2451622018543628765856145019555233443087287885248125 : Int) = (351740662529640780503993408916376056903764661777607 : Int) * 7 * 350231716934804109408020717079319063298183983606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH4)) = N3.frac (351740662529640780503993408916376056903764661777607) (2451622018543628765856145019555233443087287885248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2451622018543628765856145019555233443087287885248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2451622018543628765856145019555233443087287885248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351740662529640780503993408916376056903764661777607 : Int) * 2451622018543628765856145019555233443087287885248125 = (351740662529640780503993408916376056903764661777607 : Int) * 2451622018543628765856145019555233443087287885248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH4)) = q11EdgeS001G009082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 3 2 q11EdgeS001G009082P00LogH4 q11EdgeS001G009082P00LogH3 q11EdgeS001G009082P00LogH4_exact hBridge32
theorem q11EdgeS001G009082P00LogH2_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 2 4 = q11EdgeS001G009082P00LogH2 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH2 = N3.frac (2777662938222337143617458963049208234548425892197559226310423779100445798368) (13833590232094430994087151147831741273236192872512711788529066071880496203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P00LogH3 = N3.frac (351740662529640780503993408916376056903764661777607) (2451622018543628765856145019555233443087287885248125) := rfl
  have hInt19 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2451622018543628765856145019555233443087287885248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31116367737348625065049 : Int) * (351740662529640780503993408916376056903764661777607 : Int) * (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) = (10944891803450944800028733482859979901187317695016868604610564724346557743 : Int) * 5642627667503244082472025 * 2451622018543628765856145019555233443087287885248125 := rfl
  have hBridge23 : ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH3) = N3.frac (10944891803450944800028733482859979901187317695016868604610564724346557743) (13833590232094430994087151147831741273236192872512711788529066071880496203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13833590232094430994087151147831741273236192872512711788529066071880496203125 + (10944891803450944800028733482859979901187317695016868604610564724346557743 : Int) * 5) * (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) = (2777662938222337143617458963049208234548425892197559226310423779100445798368 : Int) * 5 * 13833590232094430994087151147831741273236192872512711788529066071880496203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH3)) = N3.frac (2777662938222337143617458963049208234548425892197559226310423779100445798368) (13833590232094430994087151147831741273236192872512711788529066071880496203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2777662938222337143617458963049208234548425892197559226310423779100445798368 : Int) * 13833590232094430994087151147831741273236192872512711788529066071880496203125 = (2777662938222337143617458963049208234548425892197559226310423779100445798368 : Int) * 13833590232094430994087151147831741273236192872512711788529066071880496203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH3)) = q11EdgeS001G009082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 2 3 q11EdgeS001G009082P00LogH3 q11EdgeS001G009082P00LogH2 q11EdgeS001G009082P00LogH3_exact hBridge32
theorem q11EdgeS001G009082P00LogH1_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 1 5 = q11EdgeS001G009082P00LogH1 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH1 = N3.frac (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407) (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P00LogH2 = N3.frac (2777662938222337143617458963049208234548425892197559226310423779100445798368) (13833590232094430994087151147831741273236192872512711788529066071880496203125) := rfl
  have hInt19 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13833590232094430994087151147831741273236192872512711788529066071880496203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31116367737348625065049 : Int) * (2777662938222337143617458963049208234548425892197559226310423779100445798368 : Int) * (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) = (86430781436130518550916994302864303739062486504268963365520281973630228124910891776376942738040032 : Int) * 5642627667503244082472025 * 13833590232094430994087151147831741273236192872512711788529066071880496203125 := rfl
  have hBridge23 : ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH2) = N3.frac (86430781436130518550916994302864303739062486504268963365520281973630228124910891776376942738040032) (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 + (86430781436130518550916994302864303739062486504268963365520281973630228124910891776376942738040032 : Int) * 3) * (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) = (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407 : Int) * 3 * 78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH2)) = N3.frac (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407) (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407 : Int) * 78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 = (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407 : Int) * 78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH2)) = q11EdgeS001G009082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 1 4 q11EdgeS001G009082P00LogH2 q11EdgeS001G009082P00LogH1 q11EdgeS001G009082P00LogH2_exact hBridge32
theorem q11EdgeS001G009082P00LogH0_exact : hsum (q11EdgeS001G009082P00LogY ^ 2) 0 6 = q11EdgeS001G009082P00LogH0 := by
  have hBridge1 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt2 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge6 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge8 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P00LogH0 = N3.frac (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068) (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P00LogH1 = N3.frac (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407) (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125) := rfl
  have hInt19 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31116367737348625065049 : Int) * (26105697109609017221051850917036964292578451478589258321016546304927163348485862757576549401581399407 : Int) * (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) = (812314471302433276494402145990669022088163018108632396809496920898719207731114940622037726666671124340009009350733825025943 : Int) * 5642627667503244082472025 * 78057798984518660107502801768202299966518166976254968072953078068860599361082855597400517376530078125 := rfl
  have hBridge23 : ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH1) = N3.frac (812314471302433276494402145990669022088163018108632396809496920898719207731114940622037726666671124340009009350733825025943) (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 + (812314471302433276494402145990669022088163018108632396809496920898719207731114940622037726666671124340009009350733825025943 : Int) * 1) * (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) = (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068 : Int) * 1 * 440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH1)) = N3.frac (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068) (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068 : Int) * 440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 = (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068 : Int) * 440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P00LogY ^ 2) * q11EdgeS001G009082P00LogH1)) = q11EdgeS001G009082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 0 5 q11EdgeS001G009082P00LogH1 q11EdgeS001G009082P00LogH0 q11EdgeS001G009082P00LogH1_exact hBridge32
theorem q11EdgeS001G009082P00LogP0_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P00LogP0 := by
  have hBridge1 : q11EdgeS001G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P00LogP1_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P00LogP1 := by
  have hBridge1 : q11EdgeS001G009082P00LogP1 = N3.frac (31116367737348625065049) (5642627667503244082472025) := rfl
  have hBridge2 : q11EdgeS001G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt4 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge8 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge10 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31116367737348625065049 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 1 * 5642627667503244082472025 := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogP0 * (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31116367737348625065049 : Int) * 5642627667503244082472025 = (31116367737348625065049 : Int) * 5642627667503244082472025 := rfl
  have hBridge19 : (q11EdgeS001G009082P00LogP0 * (q11EdgeS001G009082P00LogY ^ 2)) = q11EdgeS001G009082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 0 q11EdgeS001G009082P00LogP0 q11EdgeS001G009082P00LogP1 q11EdgeS001G009082P00LogP0_exact hBridge19
theorem q11EdgeS001G009082P00LogP2_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P00LogP2 := by
  have hBridge1 : q11EdgeS001G009082P00LogP2 = N3.frac (968228341165910392621921999284206419481372401) (31839246994073100855274610643574460299834907600625) := rfl
  have hBridge2 : q11EdgeS001G009082P00LogP1 = N3.frac (31116367737348625065049) (5642627667503244082472025) := rfl
  have hBridge3 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt4 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge8 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge10 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge9.trans hBridge8
  have hInt11 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31839246994073100855274610643574460299834907600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31116367737348625065049 : Int) * (31116367737348625065049 : Int) * (31839246994073100855274610643574460299834907600625 : Int) = (968228341165910392621921999284206419481372401 : Int) * 5642627667503244082472025 * 5642627667503244082472025 := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogP1 * (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (968228341165910392621921999284206419481372401) (31839246994073100855274610643574460299834907600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31839246994073100855274610643574460299834907600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31839246994073100855274610643574460299834907600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (968228341165910392621921999284206419481372401 : Int) * 31839246994073100855274610643574460299834907600625 = (968228341165910392621921999284206419481372401 : Int) * 31839246994073100855274610643574460299834907600625 := rfl
  have hBridge19 : (q11EdgeS001G009082P00LogP1 * (q11EdgeS001G009082P00LogY ^ 2)) = q11EdgeS001G009082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 1 q11EdgeS001G009082P00LogP1 q11EdgeS001G009082P00LogP2 q11EdgeS001G009082P00LogP1_exact hBridge19
theorem q11EdgeS001G009082P00LogP3_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P00LogP3 := by
  have hBridge1 : q11EdgeS001G009082P00LogP3 = N3.frac (30127749117441511773635027412586740411462325045388663371142418312649) (179657016001226376546586378543269367184885621720944308941935923011435015625) := rfl
  have hBridge2 : q11EdgeS001G009082P00LogP2 = N3.frac (968228341165910392621921999284206419481372401) (31839246994073100855274610643574460299834907600625) := rfl
  have hBridge3 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt4 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge8 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge10 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge9.trans hBridge8
  have hInt11 : (31839246994073100855274610643574460299834907600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179657016001226376546586378543269367184885621720944308941935923011435015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (968228341165910392621921999284206419481372401 : Int) * (31116367737348625065049 : Int) * (179657016001226376546586378543269367184885621720944308941935923011435015625 : Int) = (30127749117441511773635027412586740411462325045388663371142418312649 : Int) * 31839246994073100855274610643574460299834907600625 * 5642627667503244082472025 := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogP2 * (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (30127749117441511773635027412586740411462325045388663371142418312649) (179657016001226376546586378543269367184885621720944308941935923011435015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179657016001226376546586378543269367184885621720944308941935923011435015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179657016001226376546586378543269367184885621720944308941935923011435015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30127749117441511773635027412586740411462325045388663371142418312649 : Int) * 179657016001226376546586378543269367184885621720944308941935923011435015625 = (30127749117441511773635027412586740411462325045388663371142418312649 : Int) * 179657016001226376546586378543269367184885621720944308941935923011435015625 := rfl
  have hBridge19 : (q11EdgeS001G009082P00LogP2 * (q11EdgeS001G009082P00LogY ^ 2)) = q11EdgeS001G009082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 2 q11EdgeS001G009082P00LogP2 q11EdgeS001G009082P00LogP3 q11EdgeS001G009082P00LogP2_exact hBridge19
theorem q11EdgeS001G009082P00LogP4_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P00LogP4 := by
  have hBridge1 : q11EdgeS001G009082P00LogP4 = N3.frac (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801) (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625) := rfl
  have hBridge2 : q11EdgeS001G009082P00LogP3 = N3.frac (30127749117441511773635027412586740411462325045388663371142418312649) (179657016001226376546586378543269367184885621720944308941935923011435015625) := rfl
  have hBridge3 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt4 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge8 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge10 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge9.trans hBridge8
  have hInt11 : (179657016001226376546586378543269367184885621720944308941935923011435015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30127749117441511773635027412586740411462325045388663371142418312649 : Int) * (31116367737348625065049 : Int) * (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 : Int) = (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801 : Int) * 179657016001226376546586378543269367184885621720944308941935923011435015625 * 5642627667503244082472025 := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogP3 * (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801) (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801 : Int) * 1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 = (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801 : Int) * 1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 := rfl
  have hBridge19 : (q11EdgeS001G009082P00LogP3 * (q11EdgeS001G009082P00LogY ^ 2)) = q11EdgeS001G009082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 3 q11EdgeS001G009082P00LogP3 q11EdgeS001G009082P00LogP4 q11EdgeS001G009082P00LogP3_exact hBridge19
theorem q11EdgeS001G009082P00LogP5_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P00LogP5 := by
  have hBridge1 : q11EdgeS001G009082P00LogP5 = N3.frac (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249) (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625) := rfl
  have hBridge2 : q11EdgeS001G009082P00LogP4 = N3.frac (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801) (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625) := rfl
  have hBridge3 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt4 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge8 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge10 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge9.trans hBridge8
  have hInt11 : (1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (937466120636890569433490613576661047848118346570639795641531006661121011819003426444504801 : Int) * (31116367737348625065049 : Int) * (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 : Int) = (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249 : Int) * 1013737649149592988409127295690938960604132038652661923025364650244942848845231890875331394500390625 * 5642627667503244082472025 := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogP4 * (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249) (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249 : Int) * 5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 = (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249 : Int) * 5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 := rfl
  have hBridge19 : (q11EdgeS001G009082P00LogP4 * (q11EdgeS001G009082P00LogY ^ 2)) = q11EdgeS001G009082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 4 q11EdgeS001G009082P00LogP4 q11EdgeS001G009082P00LogP5 q11EdgeS001G009082P00LogP4_exact hBridge19
theorem q11EdgeS001G009082P00LogP6_exact : (q11EdgeS001G009082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P00LogP6 := by
  have hBridge1 : q11EdgeS001G009082P00LogP6 = N3.frac (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201) (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625) := rfl
  have hBridge2 : q11EdgeS001G009082P00LogP5 = N3.frac (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249) (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625) := rfl
  have hBridge3 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hInt4 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge8 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge10 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge9.trans hBridge8
  have hInt11 : (5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29170540551043115794008095351666995321683097375742715488593848257784314758300817667154902578136574710037217800249 : Int) * (31116367737348625065049 : Int) * (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 : Int) = (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201 : Int) * 5720144106681189891300186511956006597008045920518399626138059710090169886071719556625322405628446690293979105208578134765625 * 5642627667503244082472025 := rfl
  have hBridge15 : (q11EdgeS001G009082P00LogP5 * (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201) (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201 : Int) * 32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 = (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201 : Int) * 32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 := rfl
  have hBridge19 : (q11EdgeS001G009082P00LogP5 * (q11EdgeS001G009082P00LogY ^ 2)) = q11EdgeS001G009082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00LogY ^ 2) 5 q11EdgeS001G009082P00LogP5 q11EdgeS001G009082P00LogP6 q11EdgeS001G009082P00LogP5_exact hBridge19
def q11EdgeS001G009082P00LogPositive : QI := ⟨((210980869545 : Rat) / 137438953472), ((843923478181 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082P00LogPositive_exact : logPos q11EdgeS001G009082P00LogArgument q11EdgeS001G009082P00LogK = q11EdgeS001G009082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P00LogArgument q11EdgeS001G009082P00LogK q11EdgeS001G009082P00LogDown q11EdgeS001G009082P00LogUp q11EdgeS001G009082P00LogY q11EdgeS001G009082P00LogH0 q11EdgeS001G009082P00LogP6 q11EdgeS001G009082P00LogPositive
    q11EdgeS001G009082P00LogDown_exact q11EdgeS001G009082P00LogUp_exact q11EdgeS001G009082P00LogY_exact q11EdgeS001G009082P00LogH0_exact q11EdgeS001G009082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00LogDown = N3.frac (1275909949019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P00LogUp = N3.frac (318977487255) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G009082P00LogY = N3.frac (176398321243) (2375421576795) := rfl
  have hBridge7 : q11EdgeS001G009082P00LogH0 = N3.frac (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068) (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125) := rfl
  have hBridge8 : q11EdgeS001G009082P00LogP6 = N3.frac (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201) (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1275909949019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275909949018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2375421576795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375421576794 rfl
  have hInt15 : (0 : Int) * 2375421576795 ≤ (176398321243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176398321243 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G009082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176398321243 : Int) * (441263410685754054906608763566603176991707698898025403609440094597841800435253520800771862960057066276976400110411250201979068 : Int) * (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) = (77838124870927482701105833039340701641287641017370202244272745514234406807671347784361337684783719254738225041406024381969952271425741524 : Int) * 2375421576795 * 440451096214451621630114361420612507969619535879916771212630597676943081227522405860149825233390395152636391101060516376953125 := rfl
  have hBridge21 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0) = N3.frac (77838124870927482701105833039340701641287641017370202244272745514234406807671347784361337684783719254738225041406024381969952271425741524) (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (77838124870927482701105833039340701641287641017370202244272745514234406807671347784361337684783719254738225041406024381969952271425741524 : Int) * (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) = (155676249741854965402211666078681403282575282034740404488545491028468813615342695568722675369567438509476450082812048763939904542851483048 : Int) * 1 * 1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) = N3.frac (155676249741854965402211666078681403282575282034740404488545491028468813615342695568722675369567438509476450082812048763939904542851483048) (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76670635155231444711355972904934331619025108153778957222167584955472582610886574233557827879085029078762480197069281450416050661993394928498913234871678466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176398321243 : Int) * (907681266883497791585750534665920273921757368495398147144833916807092441016255807852202928435628801229154335192402867535335788313397201 : Int) * (76670635155231444711355972904934331619025108153778957222167584955472582610886574233557827879085029078762480197069281450416050661993394928498913234871678466796875 : Int) = (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * 2375421576795 * 32276643398464910301705691510094419917191172435326896742846921941450480311471854032674536893702430632577973958829526162873657994638353332343994140625 := rfl
  have hBridge31 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) = N3.frac (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843) (76670635155231444711355972904934331619025108153778957222167584955472582610886574233557827879085029078762480197069281450416050661993394928498913234871678466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2375421576795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176398321243 : Int) * (176398321243 : Int) * (5642627667503244082472025 : Int) = (31116367737348625065049 : Int) * 2375421576795 * 2375421576795 := rfl
  have hBridge36 : (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) = N3.frac (31116367737348625065049) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G009082P00LogY ^ 2) = (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogY) := pow_two q11EdgeS001G009082P00LogY
  have hBridge38 : (q11EdgeS001G009082P00LogY ^ 2) = N3.frac (31116367737348625065049) (5642627667503244082472025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5642627667503244082472025 - (31116367737348625065049 : Int) * 1) * (5642627667503244082472025 : Int) = (5611511299765895457406976 : Int) * 1 * 5642627667503244082472025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2)) = N3.frac (5611511299765895457406976) (5642627667503244082472025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76670635155231444711355972904934331619025108153778957222167584955472582610886574233557827879085029078762480197069281450416050661993394928498913234871678466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5642627667503244082472025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76247833613338835080812513336361059319322115843521481739892857248720939922234508133356886569265948794756558586916165008193555121744464101029404527820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5611511299765895457406976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * 5642627667503244082472025 * (76247833613338835080812513336361059319322115843521481739892857248720939922234508133356886569265948794756558586916165008193555121744464101029404527820800000000000 : Int) = (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * 76670635155231444711355972904934331619025108153778957222167584955472582610886574233557827879085029078762480197069281450416050661993394928498913234871678466796875 * (5611511299765895457406976 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))) = N3.frac (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843) (76247833613338835080812513336361059319322115843521481739892857248720939922234508133356886569265948794756558586916165008193555121744464101029404527820800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76247833613338835080812513336361059319322115843521481739892857248720939922234508133356886569265948794756558586916165008193555121744464101029404527820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * (38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 : Int) = (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * 1 * 76247833613338835080812513336361059319322115843521481739892857248720939922234508133356886569265948794756558586916165008193555121744464101029404527820800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2)))) = N3.frac (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843) (38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G009082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G009082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G009082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G009082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((318977487255 : Int) * 1099511627776 - (1275909949019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G009082P00LogUp - q11EdgeS001G009082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275909949019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1275909949019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1275909949019 : Int) = (1 : Int) * 1099511627776 * (1275909949019 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G009082P00LogUp - q11EdgeS001G009082P00LogDown) / q11EdgeS001G009082P00LogDown) = N3.frac (1) (1275909949019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (978513864704515050203760587816633594597967153325192348995291668025252062335342854378080044305579676199375835198757450938483957395720622629877358107033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((155676249741854965402211666078681403282575282034740404488545491028468813615342695568722675369567438509476450082812048763939904542851483048 : Int) * 38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 - (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * 1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375) * (978513864704515050203760587816633594597967153325192348995291668025252062335342854378080044305579676199375835198757450938483957395720622629877358107033600000000000 : Int) = (145596505755262007767607229802757508433836733593455175576487817680912832345037940919978266941613469708837890215497574592757214576958005550006249719595891537442171 : Int) * 1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 * 38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) = N3.frac (145596505755262007767607229802757508433836733593455175576487817680912832345037940919978266941613469708837890215497574592757214576958005550006249719595891537442171) (978513864704515050203760587816633594597967153325192348995291668025252062335342854378080044305579676199375835198757450938483957395720622629877358107033600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G009082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (978513864704515050203760587816633594597967153325192348995291668025252062335342854378080044305579676199375835198757450938483957395720622629877358107033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9555799460005029787146099490396812447245772981691331533157145195559102171243582562285937932671676525384529640612865731821132396442584205369896075264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((145596505755262007767607229802757508433836733593455175576487817680912832345037940919978266941613469708837890215497574592757214576958005550006249719595891537442171 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 978513864704515050203760587816633594597967153325192348995291668025252062335342854378080044305579676199375835198757450938483957395720622629877358107033600000000000) * (9555799460005029787146099490396812447245772981691331533157145195559102171243582562285937932671676525384529640612865731821132396442584205369896075264000000000000000000000 : Int) = (14668991783913699080876813414158177707963617801624764547652024845485658087851716713263415941504069320086138744627313018379260867036064315929379471244394400937002501094051 : Int) * 978513864704515050203760587816633594597967153325192348995291668025252062335342854378080044305579676199375835198757450938483957395720622629877358107033600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogK : Rat) * L2.lo)) = N3.frac (14668991783913699080876813414158177707963617801624764547652024845485658087851716713263415941504069320086138744627313018379260867036064315929379471244394400937002501094051) (9555799460005029787146099490396812447245772981691331533157145195559102171243582562285937932671676525384529640612865731821132396442584205369896075264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((155676249741854965402211666078681403282575282034740404488545491028468813615342695568722675369567438509476450082812048763939904542851483048 : Int) * 38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 + (160113451701968460895624285195258012163476711734953569927241396504819429271182521378577374035413388725923359676495581240572538040781284622655040843 : Int) * 1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375) * (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 : Int) = (87357903453162136154876758510250090288286054102847740428614127178501458442035112990408512586626542008423024861671303195132364810077012964175405895323912697723267 : Int) * 1046257037470818926518850984661925879895893141876107974447272238553627398024947037479509046110843891337283660850579478008858912785302734375 * 38123916806669417540406256668180529659661057921760740869946428624360469961117254066678443284632974397378279293458082504096777560872232050514702263910400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) = N3.frac (87357903453162136154876758510250090288286054102847740428614127178501458442035112990408512586626542008423024861671303195132364810077012964175405895323912697723267) (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275909949019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((87357903453162136154876758510250090288286054102847740428614127178501458442035112990408512586626542008423024861671303195132364810077012964175405895323912697723267 : Int) * 1275909949019 + (1 : Int) * 587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000) * (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 : Int) = (87357903453622284866213412727848686600003979916149898245350748934304680247193158688117232972480655557036885265307016324484392396708365307593363426316552697723267 : Int) * 587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 * 1275909949019 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogUp - q11EdgeS001G009082P00LogDown) / q11EdgeS001G009082P00LogDown)) = N3.frac (87357903453622284866213412727848686600003979916149898245350748934304680247193158688117232972480655557036885265307016324484392396708365307593363426316552697723267) (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G009082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (28667398380015089361438298471190437341737318945073994599471435586677306513730747686857813798015029576153588921838597195463397189327752616109688225792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((87357903453622284866213412727848686600003979916149898245350748934304680247193158688117232972480655557036885265307016324484392396708365307593363426316552697723267 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000) * (28667398380015089361438298471190437341737318945073994599471435586677306513730747686857813798015029576153588921838597195463397189327752616109688225792000000000000000000000 : Int) = (44006975351763806237104233771958888573106988779164174170933399678534474832840538037141838414468994344876963459915882765111870230638079223116058059408665747850744672702487 : Int) * 587108318822709030122256352689980156758780291995115409397175000815151237401205712626848026583347805719625501119254470563090374437432373577926414864220160000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogUp - q11EdgeS001G009082P00LogDown) / q11EdgeS001G009082P00LogDown)) + ((q11EdgeS001G009082P00LogK : Rat) * L2.hi)) = N3.frac (44006975351763806237104233771958888573106988779164174170933399678534474832840538037141838414468994344876963459915882765111870230638079223116058059408665747850744672702487) (28667398380015089361438298471190437341737318945073994599471435586677306513730747686857813798015029576153588921838597195463397189327752616109688225792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9555799460005029787146099490396812447245772981691331533157145195559102171243582562285937932671676525384529640612865731821132396442584205369896075264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687846956360 : Int) * 9555799460005029787146099490396812447245772981691331533157145195559102171243582562285937932671676525384529640612865731821132396442584205369896075264000000000000000000000 ≤ (14668991783913699080876813414158177707963617801624764547652024845485658087851716713263415941504069320086138744627313018379260867036064315929379471244394400937002501094051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7700251794617514824883078695413175227139592106634216771303221208672310379592647225527029307113351101128040795614605970351533977551690085670388610543999608103235879960576 rfl
  have hInt114 : (14668991783913699080876813414158177707963617801624764547652024845485658087851716713263415941504069320086138744627313018379260867036064315929379471244394400937002501094051 : Int) * 1099511627776 < ((1687846956360 : Int)+1) * 9555799460005029787146099490396812447245772981691331533157145195559102171243582562285937932671676525384529640612865731821132396442584205369896075264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855547665387514962263020794983637220106180875057114761853923986886791791650935336758908625558325424256488844998259761469598418890894119699507464720000391896764120039423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogK : Rat) * L2.lo))) = N3.frac (1687846956360) 1099511627776 := root129_rdn_cert (1687846956360 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (28667398380015089361438298471190437341737318945073994599471435586677306513730747686857813798015029576153588921838597195463397189327752616109688225792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687846956362 : Int)-1) * 28667398380015089361438298471190437341737318945073994599471435586677306513730747686857813798015029576153588921838597195463397189327752616109688225792000000000000000000000 < (44006975351763806237104233771958888573106988779164174170933399678534474832840538037141838414468994344876963459915882765111870230638079223116058059408665747850744672702487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19402160482874367290290847508857796969123016775743731498481349319883140733664562935833629373177893064141386647370757040461708969289955437280449756756648576871834333478911 rfl
  have hInt118 : (44006975351763806237104233771958888573106988779164174170933399678534474832840538037141838414468994344876963459915882765111870230638079223116058059408665747850744672702487 : Int) * 1099511627776 ≤ (1687846956362 : Int) * 28667398380015089361438298471190437341737318945073994599471435586677306513730747686857813798015029576153588921838597195463397189327752616109688225792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9265237897140722071147450962332640372614302169330263100990086266794165780066184751024184424837136512012202274467840155001688220037797178829238469035351423128165666521088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogUp - q11EdgeS001G009082P00LogDown) / q11EdgeS001G009082P00LogDown)) + ((q11EdgeS001G009082P00LogK : Rat) * L2.hi))) = N3.frac (1687846956362) 1099511627776 := root129_rup_cert (1687846956362 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G009082P00LogPositive.lo = N3.frac (210980869545) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G009082P00LogPositive.hi = N3.frac (843923478181) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687846956360 : Int) * 137438953472 = (210980869545 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogK : Rat) * L2.lo))) = q11EdgeS001G009082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687846956362 : Int) * 549755813888 = (843923478181 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P00LogY * q11EdgeS001G009082P00LogP6) / ((1 : Rat) - (q11EdgeS001G009082P00LogY ^ 2))))) + ((q11EdgeS001G009082P00LogUp - q11EdgeS001G009082P00LogDown) / q11EdgeS001G009082P00LogDown)) + ((q11EdgeS001G009082P00LogK : Rat) * L2.hi))) = q11EdgeS001G009082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G009082P00LogValue : QI := ⟨((210980869545 : Rat) / 137438953472), ((843923478181 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082P00LogValue_exact : logI q11EdgeS001G009082P00LogArgument = q11EdgeS001G009082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P00LogArgument q11EdgeS001G009082P00LogK q11EdgeS001G009082P00LogPositive q11EdgeS001G009082P00LogValue q11EdgeS001G009082P00LogK_exact q11EdgeS001G009082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00LogArgument = N3.frac (116378431297219473962328941953029239469391441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (116378431297219473962328941953029239469391441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116378431297219473962328941953029239469391440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P00LogPositive.lo = N3.frac (210980869545) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G009082P00LogPositive.hi = N3.frac (843923478181) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G009082P00LogValue.lo = N3.frac (210980869545) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G009082P00LogValue.hi = N3.frac (843923478181) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210980869545 : Int) * 137438953472 = (210980869545 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G009082P00LogPositive.lo = q11EdgeS001G009082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (843923478181 : Int) * 549755813888 = (843923478181 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G009082P00LogPositive.hi = q11EdgeS001G009082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P00AtanMagnitude : Rat := ((10779112946596275329271 : Rat) / 434919971650000000000)
def q11EdgeS001G009082P00AtanReduced : Rat := ((434919971650000000000 : Rat) / 10779112946596275329271)
def q11EdgeS001G009082P00AtanRatio : Rat := ((434919971650000000000 : Rat) / 10779112946596275329271)
def q11EdgeS001G009082P00AtanDown : Rat := ((44363536067 : Rat) / 1099511627776)
def q11EdgeS001G009082P00AtanUp : Rat := ((11090884017 : Rat) / 274877906944)
def q11EdgeS001G009082P00AtanIndex : Nat := 0
theorem q11EdgeS001G009082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P00AtanArgument = q11EdgeS001G009082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P00AtanArgument = N3.frac (10779112946596275329271) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (10779112946596275329271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779112946596275329271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P00AtanMagnitude = N3.frac (10779112946596275329271) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779112946596275329271 : Int) * 434919971650000000000 = (10779112946596275329271 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P00AtanArgument = q11EdgeS001G009082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P00AtanMagnitude = q11EdgeS001G009082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P00AtanMagnitude = N3.frac (10779112946596275329271) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (10779112946596275329271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10344192974946275329270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (10779112946596275329271 : Int) = (434919971650000000000 : Int) * 1 * (10779112946596275329271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P00AtanMagnitude) = N3.frac (434919971650000000000) (10779112946596275329271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P00AtanReduced = N3.frac (434919971650000000000) (10779112946596275329271) := rfl
  have hInt14 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 10779112946596275329271 = (434919971650000000000 : Int) * 10779112946596275329271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P00AtanMagnitude) = q11EdgeS001G009082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P00AtanIndex_exact : atIdx q11EdgeS001G009082P00AtanReduced = q11EdgeS001G009082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P00AtanReduced = N3.frac (434919971650000000000) (10779112946596275329271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10779112946596275329271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10779112946596275329270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 10779112946596275329271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7299753173396275329270 rfl
  have hBridge13 : q11EdgeS001G009082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P00AtanIndex]
theorem q11EdgeS001G009082P00AtanRatio_exact : (q11EdgeS001G009082P00AtanReduced - (q11EdgeS001G009082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P00AtanReduced * ((q11EdgeS001G009082P00AtanIndex : Rat) / 4)) = q11EdgeS001G009082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P00AtanReduced = N3.frac (434919971650000000000) (10779112946596275329271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 10779112946596275329271) * (10779112946596275329271 : Int) = (434919971650000000000 : Int) * 10779112946596275329271 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P00AtanReduced - ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (10779112946596275329271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10779112946596275329271 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P00AtanReduced * ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P00AtanReduced * ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (10779112946596275329271 : Int) = (434919971650000000000 : Int) * 10779112946596275329271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P00AtanReduced - ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P00AtanReduced * ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (10779112946596275329271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P00AtanRatio = N3.frac (434919971650000000000) (10779112946596275329271) := rfl
  have hInt35 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10779112946596275329271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 10779112946596275329271 = (434919971650000000000 : Int) * 10779112946596275329271 := rfl
  have hBridge38 : ((q11EdgeS001G009082P00AtanReduced - ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P00AtanReduced * ((q11EdgeS001G009082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P00AtanDown_exact : rdn q11EdgeS001G009082P00AtanRatio = q11EdgeS001G009082P00AtanDown := by
  have hBridge1 : q11EdgeS001G009082P00AtanRatio = N3.frac (434919971650000000000) (10779112946596275329271) := rfl
  have hInt2 : 0 < (10779112946596275329271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44363536067 : Int) * 10779112946596275329271 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4592767092423690682843 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((44363536067 : Int)+1) * 10779112946596275329271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6186345854172584646427 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P00AtanRatio) = N3.frac (44363536067) 1099511627776 := root129_rdn_cert (44363536067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44363536067 : Int) * 1099511627776 = (44363536067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P00AtanRatio) = q11EdgeS001G009082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P00AtanUp_exact : rup q11EdgeS001G009082P00AtanRatio = q11EdgeS001G009082P00AtanUp := by
  have hBridge1 : q11EdgeS001G009082P00AtanRatio = N3.frac (434919971650000000000) (10779112946596275329271) := rfl
  have hInt2 : 0 < (10779112946596275329271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44363536068 : Int)-1) * 10779112946596275329271 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4592767092423690682842 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (44363536068 : Int) * 10779112946596275329271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6186345854172584646428 rfl
  have hBridge5 : (rup q11EdgeS001G009082P00AtanRatio) = N3.frac (44363536068) 1099511627776 := root129_rup_cert (44363536068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P00AtanUp = N3.frac (11090884017) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44363536068 : Int) * 274877906944 = (11090884017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P00AtanRatio) = q11EdgeS001G009082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P00AtanH0 : Rat := ((8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G009082P00AtanH1 : Rat := ((2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082P00AtanH2 : Rat := ((1223002990703456510020451802342474003254079522433522467437627436591832114813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G009082P00AtanH3 : Rat := ((144505698863178031111493324325313307424240534510319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082P00AtanH4 : Rat := ((13280470905769608833311535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P00AtanP1 : Rat := ((1968123332368009828489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082P00AtanP2 : Rat := ((3873509451411359683844469644560503196023121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082P00AtanP3 : Rat := ((7623544329470706872482859122863165763799551624511177106088494169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082P00AtanP4 : Rat := ((15004075470173132647433067154068061762514721134690400435588464246029981204789966580641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082P00AtanP5 : Rat := ((29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082P00AtanP6 : Rat := ((58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082P00AtanH6_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 6 0 = q11EdgeS001G009082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P00AtanH5_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 5 1 = q11EdgeS001G009082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1968123332368009828489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH6)) = q11EdgeS001G009082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P00AtanDown ^ 2) 5 0 q11EdgeS001G009082P00AtanH6 q11EdgeS001G009082P00AtanH5 q11EdgeS001G009082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32c2e2dbef8f41b7 : q11EdgeS001G009082P00AtanH4 = N3.frac (13280470905769608833311535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanH4_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 4 2 = q11EdgeS001G009082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH4 = N3.frac (13280470905769608833311535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32c2e2dbef8f41b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1968123332368009828489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1968123332368009828489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH5) = N3.frac (-1968123332368009828489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1968123332368009828489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280470905769608833311535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH5)) = N3.frac (13280470905769608833311535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280470905769608833311535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280470905769608833311535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH5)) = q11EdgeS001G009082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P00AtanDown ^ 2) 4 1 q11EdgeS001G009082P00AtanH5 q11EdgeS001G009082P00AtanH4 q11EdgeS001G009082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56c2126577f2366e : q11EdgeS001G009082P00AtanH3 = N3.frac (144505698863178031111493324325313307424240534510319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanH3_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 3 3 = q11EdgeS001G009082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH3 = N3.frac (144505698863178031111493324325313307424240534510319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56c2126577f2366e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P00AtanH4 = N3.frac (13280470905769608833311535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32c2e2dbef8f41b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1968123332368009828489 : Int) * (13280470905769608833311535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26137604654479684381639159085530217385255320615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH4) = N3.frac (-26137604654479684381639159085530217385255320615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26137604654479684381639159085530217385255320615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144505698863178031111493324325313307424240534510319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH4)) = N3.frac (144505698863178031111493324325313307424240534510319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144505698863178031111493324325313307424240534510319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144505698863178031111493324325313307424240534510319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH4)) = q11EdgeS001G009082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P00AtanDown ^ 2) 3 2 q11EdgeS001G009082P00AtanH4 q11EdgeS001G009082P00AtanH3 q11EdgeS001G009082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_504fd2961271ef25 : q11EdgeS001G009082P00AtanH2 = N3.frac (1223002990703456510020451802342474003254079522433522467437627436591832114813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanH2_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 2 4 = q11EdgeS001G009082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH2 = N3.frac (1223002990703456510020451802342474003254079522433522467437627436591832114813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_504fd2961271ef25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P00AtanH3 = N3.frac (144505698863178031111493324325313307424240534510319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56c2126577f2366e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1968123332368009828489 : Int) * (144505698863178031111493324325313307424240534510319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-284405037592766076154673134473705642873363620256294108129132180790677991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH3) = N3.frac (-284405037592766076154673134473705642873363620256294108129132180790677991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-284405037592766076154673134473705642873363620256294108129132180790677991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223002990703456510020451802342474003254079522433522467437627436591832114813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH3)) = N3.frac (1223002990703456510020451802342474003254079522433522467437627436591832114813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223002990703456510020451802342474003254079522433522467437627436591832114813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223002990703456510020451802342474003254079522433522467437627436591832114813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH3)) = q11EdgeS001G009082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P00AtanDown ^ 2) 2 3 q11EdgeS001G009082P00AtanH3 q11EdgeS001G009082P00AtanH2 q11EdgeS001G009082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cb330df81b7aeb8 : q11EdgeS001G009082P00AtanH1 = N3.frac (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanH1_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 1 5 = q11EdgeS001G009082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH1 = N3.frac (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cb330df81b7aeb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P00AtanH2 = N3.frac (1223002990703456510020451802342474003254079522433522467437627436591832114813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_504fd2961271ef25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1968123332368009828489 : Int) * (1223002990703456510020451802342474003254079522433522467437627436591832114813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2407020721559328971268856081083772318070142618662308020050532443825584706035608976186614286307557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH2) = N3.frac (-2407020721559328971268856081083772318070142618662308020050532443825584706035608976186614286307557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2407020721559328971268856081083772318070142618662308020050532443825584706035608976186614286307557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH2)) = N3.frac (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH2)) = q11EdgeS001G009082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P00AtanDown ^ 2) 1 4 q11EdgeS001G009082P00AtanH2 q11EdgeS001G009082P00AtanH1 q11EdgeS001G009082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8bff2b1ea0d26d11 : q11EdgeS001G009082P00AtanH0 = N3.frac (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanH0_exact : hsum (-q11EdgeS001G009082P00AtanDown ^ 2) 0 6 = q11EdgeS001G009082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge8 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (-1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P00AtanH0 = N3.frac (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bff2b1ea0d26d11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P00AtanH1 = N3.frac (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cb330df81b7aeb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1968123332368009828489 : Int) * (2464658005767091816194981214544748920048053580703271641268782524590838198570604226300334596125437723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4850750927457822331225986221805448656975566775650706057787918286585594603268170017476214344319155459072688456371280690547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH1) = N3.frac (-4850750927457822331225986221805448656975566775650706057787918286585594603268170017476214344319155459072688456371280690547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4850750927457822331225986221805448656975566775650706057787918286585594603268170017476214344319155459072688456371280690547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH1)) = N3.frac (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P00AtanDown ^ 2)) * q11EdgeS001G009082P00AtanH1)) = q11EdgeS001G009082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P00AtanDown ^ 2) 0 5 q11EdgeS001G009082P00AtanH1 q11EdgeS001G009082P00AtanH0 q11EdgeS001G009082P00AtanH1_exact hBridge33
theorem q11EdgeS001G009082P00AtanP0_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c22d0794175d480d : q11EdgeS001G009082P00AtanP1 = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanP1_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP1 = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c22d0794175d480d
  have hBridge2 : q11EdgeS001G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge10 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1968123332368009828489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00AtanP0 * (q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1968123332368009828489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1968123332368009828489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P00AtanP0 * (q11EdgeS001G009082P00AtanDown ^ 2)) = q11EdgeS001G009082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00AtanDown ^ 2) 0 q11EdgeS001G009082P00AtanP0 q11EdgeS001G009082P00AtanP1 q11EdgeS001G009082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89991234ac3c7dd5 : q11EdgeS001G009082P00AtanP2 = N3.frac (3873509451411359683844469644560503196023121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanP2_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP2 = N3.frac (3873509451411359683844469644560503196023121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89991234ac3c7dd5
  have hBridge2 : q11EdgeS001G009082P00AtanP1 = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c22d0794175d480d
  have hBridge3 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge10 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1968123332368009828489 : Int) * (1968123332368009828489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3873509451411359683844469644560503196023121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00AtanP1 * (q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (3873509451411359683844469644560503196023121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3873509451411359683844469644560503196023121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3873509451411359683844469644560503196023121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P00AtanP1 * (q11EdgeS001G009082P00AtanDown ^ 2)) = q11EdgeS001G009082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00AtanDown ^ 2) 1 q11EdgeS001G009082P00AtanP1 q11EdgeS001G009082P00AtanP2 q11EdgeS001G009082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d09a4234bf30da01 : q11EdgeS001G009082P00AtanP3 = N3.frac (7623544329470706872482859122863165763799551624511177106088494169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanP3_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP3 = N3.frac (7623544329470706872482859122863165763799551624511177106088494169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d09a4234bf30da01
  have hBridge2 : q11EdgeS001G009082P00AtanP2 = N3.frac (3873509451411359683844469644560503196023121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89991234ac3c7dd5
  have hBridge3 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge10 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3873509451411359683844469644560503196023121 : Int) * (1968123332368009828489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7623544329470706872482859122863165763799551624511177106088494169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00AtanP2 * (q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (7623544329470706872482859122863165763799551624511177106088494169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7623544329470706872482859122863165763799551624511177106088494169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7623544329470706872482859122863165763799551624511177106088494169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P00AtanP2 * (q11EdgeS001G009082P00AtanDown ^ 2)) = q11EdgeS001G009082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00AtanDown ^ 2) 2 q11EdgeS001G009082P00AtanP2 q11EdgeS001G009082P00AtanP3 q11EdgeS001G009082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bcc904c87790d0c2 : q11EdgeS001G009082P00AtanP4 = N3.frac (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanP4_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP4 = N3.frac (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcc904c87790d0c2
  have hBridge2 : q11EdgeS001G009082P00AtanP3 = N3.frac (7623544329470706872482859122863165763799551624511177106088494169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d09a4234bf30da01
  have hBridge3 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge10 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7623544329470706872482859122863165763799551624511177106088494169 : Int) * (1968123332368009828489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00AtanP3 * (q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P00AtanP3 * (q11EdgeS001G009082P00AtanDown ^ 2)) = q11EdgeS001G009082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00AtanDown ^ 2) 3 q11EdgeS001G009082P00AtanP3 q11EdgeS001G009082P00AtanP4 q11EdgeS001G009082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d43196184ee1a9ca : q11EdgeS001G009082P00AtanP5 = N3.frac (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanP5_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP5 = N3.frac (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d43196184ee1a9ca
  have hBridge2 : q11EdgeS001G009082P00AtanP4 = N3.frac (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcc904c87790d0c2
  have hBridge3 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge10 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15004075470173132647433067154068061762514721134690400435588464246029981204789966580641 : Int) * (1968123332368009828489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00AtanP4 * (q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P00AtanP4 * (q11EdgeS001G009082P00AtanDown ^ 2)) = q11EdgeS001G009082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00AtanDown ^ 2) 4 q11EdgeS001G009082P00AtanP4 q11EdgeS001G009082P00AtanP5 q11EdgeS001G009082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04e376d9f2a5899b : q11EdgeS001G009082P00AtanP6 = N3.frac (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanP6_exact : (q11EdgeS001G009082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P00AtanP6 = N3.frac (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04e376d9f2a5899b
  have hBridge2 : q11EdgeS001G009082P00AtanP5 = N3.frac (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d43196184ee1a9ca
  have hBridge3 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44363536067 : Int) * (44363536067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1968123332368009828489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P00AtanDown ^ 2) = (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanDown) := pow_two q11EdgeS001G009082P00AtanDown
  have hBridge10 : (q11EdgeS001G009082P00AtanDown ^ 2) = N3.frac (1968123332368009828489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29529871013458259683358375954961880620298072406513393267819697365075035999637005469186460802421736197681449 : Int) * (1968123332368009828489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P00AtanP5 * (q11EdgeS001G009082P00AtanDown ^ 2)) = N3.frac (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P00AtanP5 * (q11EdgeS001G009082P00AtanDown ^ 2)) = q11EdgeS001G009082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P00AtanDown ^ 2) 5 q11EdgeS001G009082P00AtanP5 q11EdgeS001G009082P00AtanP6 q11EdgeS001G009082P00AtanP5_exact hBridge19
def q11EdgeS001G009082P00AtanSeries : QI := ⟨((6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Rat) / (45045 * 2 ^ 520)), ((6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082P00AtanShifted : QI := ⟨((6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Rat) / (45045 * 2 ^ 520)), ((6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082P00AtanPositive : QI := ⟨((4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G009082P00AtanValue : QI := ⟨((1682769341137 : Rat) / 1099511627776), ((1682769341139 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae8fa11245496e17 : q11EdgeS001G009082P00AtanSeries.lo = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1751ca8bae0e154 : q11EdgeS001G009082P00AtanSeries.hi = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanSeries_exact : atser q11EdgeS001G009082P00AtanRatio = q11EdgeS001G009082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P00AtanRatio q11EdgeS001G009082P00AtanDown q11EdgeS001G009082P00AtanUp q11EdgeS001G009082P00AtanH0 q11EdgeS001G009082P00AtanP6 q11EdgeS001G009082P00AtanSeries
    q11EdgeS001G009082P00AtanDown_exact q11EdgeS001G009082P00AtanUp_exact q11EdgeS001G009082P00AtanH0_exact q11EdgeS001G009082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00AtanDown = N3.frac (44363536067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P00AtanUp = N3.frac (11090884017) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G009082P00AtanH0 = N3.frac (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bff2b1ea0d26d11
  have hBridge7 : q11EdgeS001G009082P00AtanP6 = N3.frac (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04e376d9f2a5899b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44363536067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44363536067 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44363536067 : Int) * (8942645076643680440826533944768630695895455005377608765900446752126758415685086569374244934771358430466331802429198783857293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (396727357392061896544230397949342933847561326992445225440239829219388455930041116534451612784621222128577622546256878461565555386486631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanH0) = N3.frac (396727357392061896544230397949342933847561326992445225440239829219388455930041116534451612784621222128577622546256878461565555386486631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44363536067 : Int) * (58118428143404969657897618591421397802114372373493184619265968496354834351922683211359395612722525528865968534422421045947000561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) = N3.frac (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) / (13 : Rat)) = N3.frac (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((396727357392061896544230397949342933847561326992445225440239829219388455930041116534451612784621222128577622546256878461565555386486631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanH0) - ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) / (13 : Rat))) = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((396727357392061896544230397949342933847561326992445225440239829219388455930041116534451612784621222128577622546256878461565555386486631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2578338983097294219605181653773932918189655487650533290635495456453723451801332527442557931364337325363173644685736207085329623558392733587 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6234981294083676437197682390311150035054878137443169951934714439386539106490314192442491072065351154595856654525074047982988418055839743396389006014175724608683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanH0) + ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) / (13 : Rat))) = N3.frac (6234981294083676437197682390311150035054878137443169951934714439386539106490314192442491072065351154595856654525074047982988418055839743396389006014175724608683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11090884017 : Int) * 1099511627776 - (44363536067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082P00AtanUp - q11EdgeS001G009082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6234981294083676437197682390311150035054878137443169951934714439386539106490314192442491072065351154595856654525074047982988418055839743396389006014175724608683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanH0) + ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P00AtanUp - q11EdgeS001G009082P00AtanDown)) = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P00AtanSeries.lo = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae8fa11245496e17
  have hBridge52 : q11EdgeS001G009082P00AtanSeries.hi = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1751ca8bae0e154
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanH0) - ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) / (13 : Rat))) = q11EdgeS001G009082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanH0) + ((q11EdgeS001G009082P00AtanDown * q11EdgeS001G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P00AtanUp - q11EdgeS001G009082P00AtanDown)) = q11EdgeS001G009082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1d0643f509e7f991 : q11EdgeS001G009082P00AtanShifted.lo = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_452987fca1715d1a : q11EdgeS001G009082P00AtanShifted.hi = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanShifted_exact : atanS q11EdgeS001G009082P00AtanReduced = q11EdgeS001G009082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P00AtanReduced q11EdgeS001G009082P00AtanRatio q11EdgeS001G009082P00AtanIndex q11EdgeS001G009082P00AtanSeries q11EdgeS001G009082P00AtanShifted
    q11EdgeS001G009082P00AtanIndex_exact q11EdgeS001G009082P00AtanRatio_exact q11EdgeS001G009082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00AtanSeries.lo = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae8fa11245496e17
  have hBridge5 : q11EdgeS001G009082P00AtanSeries.hi = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1751ca8bae0e154
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P00AtanSeries.lo) = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P00AtanSeries.hi) = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P00AtanShifted.lo = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d0643f509e7f991
  have hBridge17 : q11EdgeS001G009082P00AtanShifted.hi = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_452987fca1715d1a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P00AtanSeries.lo) = q11EdgeS001G009082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P00AtanSeries.hi) = q11EdgeS001G009082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a913698c0a979c12 : q11EdgeS001G009082P00AtanPositive.lo = N3.frac (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec1488e979d07d5a : q11EdgeS001G009082P00AtanPositive.hi = N3.frac (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P00AtanPositive_exact : atanP q11EdgeS001G009082P00AtanMagnitude = q11EdgeS001G009082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P00AtanMagnitude q11EdgeS001G009082P00AtanReduced q11EdgeS001G009082P00AtanShifted q11EdgeS001G009082P00AtanPositive
    q11EdgeS001G009082P00AtanReduced_exact q11EdgeS001G009082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00AtanMagnitude = N3.frac (10779112946596275329271) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (10779112946596275329271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10344192974946275329270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P00AtanShifted.lo = N3.frac (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d0643f509e7f991
  have hBridge24 : q11EdgeS001G009082P00AtanShifted.hi = N3.frac (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_452987fca1715d1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6234981294224295600646666260373734082270911313685615555271058064876989831736639062417627414423670343008351650365968452095352179384165197460862546825797565586603 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P00AtanShifted.hi) = N3.frac (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6234981294083676419329793237446901093190969276789814828880401909968343402386330679218187551082116739418930190170216383216195060383687828295054714754514080850773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P00AtanShifted.lo) = N3.frac (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P00AtanPositive.lo = N3.frac (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a913698c0a979c12
  have hBridge46 : q11EdgeS001G009082P00AtanPositive.hi = N3.frac (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec1488e979d07d5a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P00AtanShifted.hi) = q11EdgeS001G009082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P00AtanShifted.lo) = q11EdgeS001G009082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P00AtanValue_exact : atanI q11EdgeS001G009082P00AtanArgument = q11EdgeS001G009082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P00AtanArgument q11EdgeS001G009082P00AtanMagnitude q11EdgeS001G009082P00AtanPositive q11EdgeS001G009082P00AtanValue
    q11EdgeS001G009082P00AtanMagnitude_exact q11EdgeS001G009082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00AtanArgument = N3.frac (10779112946596275329271) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (10779112946596275329271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779112946596275329271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P00AtanPositive.lo = N3.frac (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a913698c0a979c12
  have hBridge10 : q11EdgeS001G009082P00AtanPositive.hi = N3.frac (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec1488e979d07d5a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682769341137 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2410574521181681369294555908205315295130387641442006454643117055483822449869309232359802346671241809765380024042701923745817772588045726871877455348402632640112748749737951232 rfl
  have hInt13 : (4513351765220597165828450951746981552914837991892418340079619109055589146021406901139060754541967400583583540813623039458230074289605621705534551644071271345432003630267093057 : Int) * 1099511627776 < ((1682769341137 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 538423077471952841400326689666668781101585177838190614202380138033984487311662074134535679505165245411853789687816944226386053834142423729866215156866205759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P00AtanPositive.lo) = N3.frac (1682769341137) 1099511627776 := root129_rdn_cert (1682769341137 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682769341139 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2410574912110761846386072362579173810796641898300823287100183407056477558587072914437896238724153711956545730678259153593461000839973150267276069009598441145878453218101428223 rfl
  have hInt17 : (4513351765223279263875515447776421312657733906745177779930815597200388081144197092779856878906475498151314887091427225706085029960287584811528074897414883544970682615117655999 : Int) * 1099511627776 ≤ (1682769341139 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 538422686542872364308810235292810265435330920979373781745313786461329378593898392056441787452253343220688083052259714378742825582215000334467601495670397254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G009082P00AtanPositive.hi) = N3.frac (1682769341139) 1099511627776 := root129_rup_cert (1682769341139 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P00AtanValue.lo = N3.frac (1682769341137) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082P00AtanValue.hi = N3.frac (1682769341139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682769341137 : Int) * 1099511627776 = (1682769341137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P00AtanPositive.lo) = q11EdgeS001G009082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682769341139 : Int) * 1099511627776 = (1682769341139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P00AtanPositive.hi) = q11EdgeS001G009082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P00 : EV := ⟨⟨((-404045748287 : Rat) / 1099511627776), ((-101011437071 : Rat) / 274877906944)⟩, ⟨((210980869545 : Rat) / 274877906944), ((843923478181 : Rat) / 1099511627776)⟩, ⟨((1682769341137 : Rat) / 1099511627776), ((1682769341139 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082P00AtU_exact : edge q11EdgeS001G009082P00U q11EdgeS001G009082Y = q11EdgeS001G009082P00 := by
  refine q11Edge082_exact q11EdgeS001G009082P00U q11EdgeS001G009082Y q11EdgeS001G009082P00LogArgument q11EdgeS001G009082P00AtanArgument q11EdgeS001G009082P00LogValue q11EdgeS001G009082P00AtanValue q11EdgeS001G009082P00
    q11EdgeS001G009082P00LogArgument_exact q11EdgeS001G009082P00AtanArgument_exact q11EdgeS001G009082P00LogValue_exact q11EdgeS001G009082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P00U = N3.frac (10779112946596275329271) (5007214026496063645000) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (5007214026496063645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007214026496063644999 rfl
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (10779112946596275329271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779112946596275329271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P00LogValue.lo = N3.frac (210980869545) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G009082P00LogValue.hi = N3.frac (843923478181) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (210980869545 : Int) * (274877906944 : Int) = (210980869545 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) = N3.frac (210980869545) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (843923478181 : Int) * (1099511627776 : Int) = (843923478181 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) = N3.frac (843923478181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P00AtanValue.lo = N3.frac (1682769341137) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082P00AtanValue.hi = N3.frac (1682769341139) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((210980869545 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63897037399 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) - (1 : Rat)) = N3.frac (-63897037399) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10779112946596275329271 : Int) * (-63897037399 : Int) * (1376372511223876532992611450880000 : Int) = (-688753383076707294468530126406129 : Int) * 5007214026496063645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) - (1 : Rat))) = N3.frac (-688753383076707294468530126406129) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1682769341137 : Int) * (8602328195149228331203821568 : Int) = (1143546865844989404321953125 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.lo) = N3.frac (1143546865844989404321953125) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-688753383076707294468530126406129 : Int) * 8602328195149228331203821568 + (1143546865844989404321953125 : Int) * 1376372511223876532992611450880000) * (1376372511223876532992611450880000 : Int) = (-505785884541508989777017626406129 : Int) * 1376372511223876532992611450880000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.lo)) = N3.frac (-505785884541508989777017626406129) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((843923478181 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255588149595 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255588149595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1101098008979101226394089160704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10779112946596275329271 : Int) * (-255588149595 : Int) * (1101098008979101226394089160704000 : Int) = (-551002706459210012985504846059049 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) - (1 : Rat))) = N3.frac (-551002706459210012985504846059049) (1101098008979101226394089160704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1682769341139 : Int) * (8602328195149228331203821568 : Int) = (1143546865846348529233359375 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.hi) = N3.frac (1143546865846348529233359375) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1101098008979101226394089160704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1101098008979101226394089160704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-551002706459210012985504846059049 : Int) * 8602328195149228331203821568 + (1143546865846348529233359375 : Int) * 1101098008979101226394089160704000) * (1101098008979101226394089160704000 : Int) = (-404628707630877401243634846059049 : Int) * 1101098008979101226394089160704000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.hi)) = N3.frac (-404628707630877401243634846059049) (1101098008979101226394089160704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376372511223876532992611450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-404045748287 : Int) * 1376372511223876532992611450880000 ≤ (-505785884541508989777017626406129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749955164832943428607606989520896 rfl
  have hInt80 : (-505785884541508989777017626406129 : Int) * 1099511627776 < ((-404045748287 : Int)+1) * 1376372511223876532992611450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626417346390933104385004461359103 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.lo))) = N3.frac (-404045748287) 1099511627776 := root129_rdn_cert (-404045748287 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1101098008979101226394089160704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-404045748284 : Int)-1) * 1101098008979101226394089160704000 < (-404628707630877401243634846059049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959399944679310888315152788094975 rfl
  have hInt84 : (-404628707630877401243634846059049 : Int) * 1099511627776 ≤ (-404045748284 : Int) * 1101098008979101226394089160704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141698064299790338078936372609024 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.hi))) = N3.frac (-404045748284) 1099511627776 := root129_rup_cert (-404045748284 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P00.g.lo = N3.frac (-404045748287) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-404045748287 : Int) * 1099511627776 = (-404045748287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.lo))) = q11EdgeS001G009082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P00.g.hi = N3.frac (-101011437071) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-404045748284 : Int) * 274877906944 = (-101011437071 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P00AtanValue.hi))) = q11EdgeS001G009082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P00.l.lo = N3.frac (210980869545) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210980869545 : Int) * 274877906944 = (210980869545 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.lo) = q11EdgeS001G009082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P00.l.hi = N3.frac (843923478181) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (843923478181 : Int) * 1099511627776 = (843923478181 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P00LogValue.hi) = q11EdgeS001G009082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P00.a.lo = N3.frac (1682769341137) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682769341137 : Int) * 1099511627776 = (1682769341137 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082P00AtanValue.lo = q11EdgeS001G009082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P00.a.hi = N3.frac (1682769341139) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682769341139 : Int) * 1099511627776 = (1682769341139 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082P00AtanValue.hi = q11EdgeS001G009082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P00_exact : edge (q11EdgeS001G009082X - pinnedEdge 0) q11EdgeS001G009082Y = q11EdgeS001G009082P00 := by
  rw [q11EdgeS001G009082P00U_exact]
  exact q11EdgeS001G009082P00AtU_exact

end Li2Lean.P0.Q11Data
end
