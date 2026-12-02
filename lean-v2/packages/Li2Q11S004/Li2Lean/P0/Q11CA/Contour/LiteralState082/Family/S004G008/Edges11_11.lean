/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082F02U : Rat := ((400580766043932996629 : Rat) / 85473823748375605000)
def q11EdgeS004G008082F02LogArgument : Rat := ((163475728766442347744422146320803725363641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082F02AtanArgument : Rat := ((400580766043932996629 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082F02U_exact : q11EdgeS004G008082X + frequencyEdge 2 = q11EdgeS004G008082F02U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 2 + (5 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (400580766043932996629 : Int) * 85473823748375605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G008082X + frequencyEdge 2) = N3.frac (400580766043932996629) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082F02U = N3.frac (400580766043932996629) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (400580766043932996629 : Int) * 85473823748375605000 = (400580766043932996629 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X + frequencyEdge 2) = q11EdgeS004G008082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082F02LogArgument_exact : q11EdgeS004G008082F02U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082F02LogArgument := by
  have hBridge1 : q11EdgeS004G008082F02U = N3.frac (400580766043932996629) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (400580766043932996629 : Int) * (400580766043932996629 : Int) * (7305774546168377558641876159116025000000 : Int) = (160464950124344182886570583820803725363641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082F02U * q11EdgeS004G008082F02U) = N3.frac (160464950124344182886570583820803725363641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02U ^ 2) = (q11EdgeS004G008082F02U * q11EdgeS004G008082F02U) := pow_two q11EdgeS004G008082F02U
  have hBridge8 : (q11EdgeS004G008082F02U ^ 2) = N3.frac (160464950124344182886570583820803725363641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((160464950124344182886570583820803725363641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (163475728766442347744422146320803725363641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082F02U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (163475728766442347744422146320803725363641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082F02LogArgument = N3.frac (163475728766442347744422146320803725363641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163475728766442347744422146320803725363641 : Int) * 7305774546168377558641876159116025000000 = (163475728766442347744422146320803725363641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082F02U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082F02AtanArgument_exact : q11EdgeS004G008082F02U / q11EdgeS004G008082Y = q11EdgeS004G008082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G008082F02U = N3.frac (400580766043932996629) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (400580766043932996629 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (400580766043932996629 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082F02U / q11EdgeS004G008082Y) = N3.frac (400580766043932996629) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082F02AtanArgument = N3.frac (400580766043932996629) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400580766043932996629 : Int) * 54870562618750000000 = (400580766043932996629 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082F02U / q11EdgeS004G008082Y) = q11EdgeS004G008082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082F02LogK : Int := 5
def q11EdgeS004G008082F02LogDown : Rat := ((768841583385 : Rat) / 1099511627776)
def q11EdgeS004G008082F02LogUp : Rat := ((384420791693 : Rat) / 549755813888)
def q11EdgeS004G008082F02LogY : Rat := ((-330670044391 : Rat) / 1868353211161)
theorem q11EdgeS004G008082F02LogK_exact : logRed q11EdgeS004G008082F02LogArgument = q11EdgeS004G008082F02LogK := by
  have hBridge1 : q11EdgeS004G008082F02LogArgument = N3.frac (163475728766442347744422146320803725363641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1150512709750836139372168615174160901961 : Int) * 163475728766442347744422146320803725363641 + (-25744142868494913302828009792479781738131 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082F02LogArgument.num = (163475728766442347744422146320803725363641 : Int) ∧ q11EdgeS004G008082F02LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (1150512709750836139372168615174160901961) (-25744142868494913302828009792479781738131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 163475728766442347744422146320803725363641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (163475728766442347744422146320803725363641 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 163475728766442347744422146320803725363641 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116892392738694040938270018545856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163475728766442347744422146320803725363641 : Int) * 1 * (116892392738694040938270018545856400000000 : Int) = (163475728766442347744422146320803725363641 : Int) * 7305774546168377558641876159116025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082F02LogArgument / pow2z (4 : Int)) = N3.frac (163475728766442347744422146320803725363641) (116892392738694040938270018545856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (116892392738694040938270018545856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116892392738694040938270018545856399999999 rfl
  have hInt41 : (4 : Int) * 116892392738694040938270018545856400000000 < (163475728766442347744422146320803725363641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22857615344550879480186364778985576090922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G008082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G008082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 163475728766442347744422146320803725363641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G008082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G008082F02LogDown_exact : rdn (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK) = q11EdgeS004G008082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogArgument = N3.frac (163475728766442347744422146320803725363641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (233784785477388081876540037091712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163475728766442347744422146320803725363641 : Int) * 1 * (233784785477388081876540037091712800000000 : Int) = (163475728766442347744422146320803725363641 : Int) * 7305774546168377558641876159116025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK) = N3.frac (163475728766442347744422146320803725363641) (233784785477388081876540037091712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (233784785477388081876540037091712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (768841583385 : Int) * 233784785477388081876540037091712800000000 ≤ (163475728766442347744422146320803725363641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101288308841571922751453953509945436092416 rfl
  have hInt18 : (163475728766442347744422146320803725363641 : Int) * 1099511627776 < ((768841583385 : Int)+1) * 233784785477388081876540037091712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132496476635816159125086083581767363907583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK)) = N3.frac (768841583385) 1099511627776 := root129_rdn_cert (768841583385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F02LogDown = N3.frac (768841583385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (768841583385 : Int) * 1099511627776 = (768841583385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK)) = q11EdgeS004G008082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F02LogUp_exact : rup (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK) = q11EdgeS004G008082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogArgument = N3.frac (163475728766442347744422146320803725363641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (233784785477388081876540037091712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163475728766442347744422146320803725363641 : Int) * 1 * (233784785477388081876540037091712800000000 : Int) = (163475728766442347744422146320803725363641 : Int) * 7305774546168377558641876159116025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK) = N3.frac (163475728766442347744422146320803725363641) (233784785477388081876540037091712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (233784785477388081876540037091712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((768841583386 : Int)-1) * 233784785477388081876540037091712800000000 < (163475728766442347744422146320803725363641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101288308841571922751453953509945436092415 rfl
  have hInt18 : (163475728766442347744422146320803725363641 : Int) * 1099511627776 ≤ (768841583386 : Int) * 233784785477388081876540037091712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132496476635816159125086083581767363907584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK)) = N3.frac (768841583386) 1099511627776 := root129_rup_cert (768841583386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F02LogUp = N3.frac (384420791693) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (768841583386 : Int) * 549755813888 = (384420791693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082F02LogArgument / pow2z q11EdgeS004G008082F02LogK)) = q11EdgeS004G008082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F02LogY_exact : logCoordinate q11EdgeS004G008082F02LogDown = q11EdgeS004G008082F02LogY := by
  have hBridge1 : q11EdgeS004G008082F02LogDown = N3.frac (768841583385) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((768841583385 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-330670044391 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082F02LogDown - (1 : Rat)) = N3.frac (-330670044391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((768841583385 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1868353211161 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082F02LogDown + (1 : Rat)) = N3.frac (1868353211161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-330670044391 : Int) * 1099511627776 * (1868353211161 : Int) = (-330670044391 : Int) * 1099511627776 * (1868353211161 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082F02LogDown - (1 : Rat)) / (q11EdgeS004G008082F02LogDown + (1 : Rat))) = N3.frac (-330670044391) (1868353211161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082F02LogDown = ((q11EdgeS004G008082F02LogDown - (1 : Rat)) / (q11EdgeS004G008082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082F02LogDown = N3.frac (-330670044391) (1868353211161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt23 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-330670044391 : Int) * 1868353211161 = (-330670044391 : Int) * 1868353211161 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082F02LogDown = q11EdgeS004G008082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082F02LogH0 : Rat := ((1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268 : Rat) / 1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465)
def q11EdgeS004G008082F02LogH1 : Rat := ((174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363 : Rat) / 514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665)
def q11EdgeS004G008082F02LogH2 : Rat := ((30153265319280191921148514711919556051391267477018674375918287650454844527968 : Rat) / 147386306542896498272740684696611419494312970639529807320947476245563090379865)
def q11EdgeS004G008082F02LogH3 : Rat := ((1236487017646725997176888004436493263979540121796879 : Rat) / 8444407169082744379818987029699092632291752170133013)
def q11EdgeS004G008082F02LogH4 : Rat := ((39382265042529735999695060 : Rat) / 345583628443906405241824179)
def q11EdgeS004G008082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F02LogP1 : Rat := ((109342678257545910560881 : Rat) / 3490743721655620254967921)
def q11EdgeS004G008082F02LogP2 : Rat := ((11955821288533203203680317205269315408007496161 : Rat) / 12185291730278130418209216493072283740680739062241)
def q11EdgeS004G008082F02LogP3 : Rat := ((1307281520456804010467034723554176847741364900559429938964903964277841 : Rat) / 42535730604010533412046373649815705481764205090773393166218607863077370961)
def q11EdgeS004G008082F02LogP4 : Rat := ((142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921 : Rat) / 148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081)
def q11EdgeS004G008082F02LogP5 : Rat := ((15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401 : Rat) / 518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601)
def q11EdgeS004G008082F02LogP6 : Rat := ((1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281 : Rat) / 1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521)
theorem q11EdgeS004G008082F02LogH6_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 6 0 = q11EdgeS004G008082F02LogH6 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082F02LogH5_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 5 1 = q11EdgeS004G008082F02LogH5 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109342678257545910560881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3490743721655620254967921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH6)) = q11EdgeS004G008082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 5 0 q11EdgeS004G008082F02LogH6 q11EdgeS004G008082F02LogH5 q11EdgeS004G008082F02LogH6_exact hBridge32
theorem q11EdgeS004G008082F02LogH4_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 4 2 = q11EdgeS004G008082F02LogH4 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH4 = N3.frac (39382265042529735999695060) (345583628443906405241824179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38398180938211822804647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109342678257545910560881 : Int) * (1 : Int) * (38398180938211822804647131 : Int) = (109342678257545910560881 : Int) * 3490743721655620254967921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH5) = N3.frac (109342678257545910560881) (38398180938211822804647131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38398180938211822804647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345583628443906405241824179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38398180938211822804647131 + (109342678257545910560881 : Int) * 9) * (345583628443906405241824179 : Int) = (39382265042529735999695060 : Int) * 9 * 38398180938211822804647131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH5)) = N3.frac (39382265042529735999695060) (345583628443906405241824179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345583628443906405241824179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345583628443906405241824179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39382265042529735999695060 : Int) * 345583628443906405241824179 = (39382265042529735999695060 : Int) * 345583628443906405241824179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH5)) = q11EdgeS004G008082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 4 1 q11EdgeS004G008082F02LogH5 q11EdgeS004G008082F02LogH4 q11EdgeS004G008082F02LogH5_exact hBridge32
theorem q11EdgeS004G008082F02LogH3_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 3 3 = q11EdgeS004G008082F02LogH3 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH3 = N3.frac (1236487017646725997176888004436493263979540121796879) (8444407169082744379818987029699092632291752170133013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F02LogH4 = N3.frac (39382265042529735999695060) (345583628443906405241824179) := rfl
  have hInt19 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345583628443906405241824179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206343881297534911402712432814156090327393167161859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109342678257545910560881 : Int) * (39382265042529735999695060 : Int) * (1206343881297534911402712432814156090327393167161859 : Int) = (4306162335598726539167938803191024807449564947860 : Int) * 3490743721655620254967921 * 345583628443906405241824179 := rfl
  have hBridge23 : ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH4) = N3.frac (4306162335598726539167938803191024807449564947860) (1206343881297534911402712432814156090327393167161859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206343881297534911402712432814156090327393167161859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8444407169082744379818987029699092632291752170133013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1206343881297534911402712432814156090327393167161859 + (4306162335598726539167938803191024807449564947860 : Int) * 7) * (8444407169082744379818987029699092632291752170133013 : Int) = (1236487017646725997176888004436493263979540121796879 : Int) * 7 * 1206343881297534911402712432814156090327393167161859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH4)) = N3.frac (1236487017646725997176888004436493263979540121796879) (8444407169082744379818987029699092632291752170133013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8444407169082744379818987029699092632291752170133013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8444407169082744379818987029699092632291752170133013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1236487017646725997176888004436493263979540121796879 : Int) * 8444407169082744379818987029699092632291752170133013 = (1236487017646725997176888004436493263979540121796879 : Int) * 8444407169082744379818987029699092632291752170133013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH4)) = q11EdgeS004G008082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 3 2 q11EdgeS004G008082F02LogH4 q11EdgeS004G008082F02LogH3 q11EdgeS004G008082F02LogH4_exact hBridge32
theorem q11EdgeS004G008082F02LogH2_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 2 4 = q11EdgeS004G008082F02LogH2 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH2 = N3.frac (30153265319280191921148514711919556051391267477018674375918287650454844527968) (147386306542896498272740684696611419494312970639529807320947476245563090379865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F02LogH3 = N3.frac (1236487017646725997176888004436493263979540121796879) (8444407169082744379818987029699092632291752170133013) := rfl
  have hInt19 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8444407169082744379818987029699092632291752170133013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29477261308579299654548136939322283898862594127905961464189495249112618075973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109342678257545910560881 : Int) * (1236487017646725997176888004436493263979540121796879 : Int) * (29477261308579299654548136939322283898862594127905961464189495249112618075973 : Int) = (135200802140178453320075554519454430505734669822542582345758480268445290399 : Int) * 3490743721655620254967921 * 8444407169082744379818987029699092632291752170133013 := rfl
  have hBridge23 : ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH3) = N3.frac (135200802140178453320075554519454430505734669822542582345758480268445290399) (29477261308579299654548136939322283898862594127905961464189495249112618075973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29477261308579299654548136939322283898862594127905961464189495249112618075973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147386306542896498272740684696611419494312970639529807320947476245563090379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29477261308579299654548136939322283898862594127905961464189495249112618075973 + (135200802140178453320075554519454430505734669822542582345758480268445290399 : Int) * 5) * (147386306542896498272740684696611419494312970639529807320947476245563090379865 : Int) = (30153265319280191921148514711919556051391267477018674375918287650454844527968 : Int) * 5 * 29477261308579299654548136939322283898862594127905961464189495249112618075973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH3)) = N3.frac (30153265319280191921148514711919556051391267477018674375918287650454844527968) (147386306542896498272740684696611419494312970639529807320947476245563090379865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147386306542896498272740684696611419494312970639529807320947476245563090379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147386306542896498272740684696611419494312970639529807320947476245563090379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30153265319280191921148514711919556051391267477018674375918287650454844527968 : Int) * 147386306542896498272740684696611419494312970639529807320947476245563090379865 = (30153265319280191921148514711919556051391267477018674375918287650454844527968 : Int) * 147386306542896498272740684696611419494312970639529807320947476245563090379865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH3)) = q11EdgeS004G008082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 2 3 q11EdgeS004G008082F02LogH3 q11EdgeS004G008082F02LogH2 q11EdgeS004G008082F02LogH3_exact hBridge32
theorem q11EdgeS004G008082F02LogH1_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 1 5 = q11EdgeS004G008082F02LogH1 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH1 = N3.frac (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363) (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F02LogH2 = N3.frac (30153265319280191921148514711919556051391267477018674375918287650454844527968) (147386306542896498272740684696611419494312970639529807320947476245563090379865) := rfl
  have hInt19 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147386306542896498272740684696611419494312970639529807320947476245563090379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109342678257545910560881 : Int) * (30153265319280191921148514711919556051391267477018674375918287650454844527968 : Int) * (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) = (3297038788220471390050194613173718570785636801939248578355448353792329199979246961842802664571219808 : Int) * 3490743721655620254967921 * 147386306542896498272740684696611419494312970639529807320947476245563090379865 := rfl
  have hBridge23 : ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH2) = N3.frac (3297038788220471390050194613173718570785636801939248578355448353792329199979246961842802664571219808) (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 + (3297038788220471390050194613173718570785636801939248578355448353792329199979246961842802664571219808 : Int) * 3) * (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) = (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363 : Int) * 3 * 514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH2)) = N3.frac (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363) (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363 : Int) * 514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 = (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363 : Int) * 514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH2)) = q11EdgeS004G008082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 1 4 q11EdgeS004G008082F02LogH2 q11EdgeS004G008082F02LogH1 q11EdgeS004G008082F02LogH2_exact hBridge32
theorem q11EdgeS004G008082F02LogH0_exact : hsum (q11EdgeS004G008082F02LogY ^ 2) 0 6 = q11EdgeS004G008082F02LogH0 := by
  have hBridge1 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt2 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge6 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge8 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F02LogH0 = N3.frac (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268) (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F02LogH1 = N3.frac (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363) (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665) := rfl
  have hInt19 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109342678257545910560881 : Int) * (174792980195762676847680479904683329590200878645001539389180519702362657993826945435382375927664323363 : Int) * (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) = (19112332595222872583141720039054626538641463259554382588243429678362545467404024656684389960845102590563490841742388682162803 : Int) * 3490743721655620254967921 * 514487824222626616372890855874528833058245725529186872432475214045710986381543095420618719789279310665 := rfl
  have hBridge23 : ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH1) = N3.frac (19112332595222872583141720039054626538641463259554382588243429678362545467404024656684389960845102590563490841742388682162803) (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 + (19112332595222872583141720039054626538641463259554382588243429678362545467404024656684389960845102590563490841742388682162803 : Int) * 1) * (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) = (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268 : Int) * 1 * 1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH1)) = N3.frac (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268) (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268 : Int) * 1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 = (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268 : Int) * 1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F02LogY ^ 2) * q11EdgeS004G008082F02LogH1)) = q11EdgeS004G008082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 0 5 q11EdgeS004G008082F02LogH1 q11EdgeS004G008082F02LogH0 q11EdgeS004G008082F02LogH1_exact hBridge32
theorem q11EdgeS004G008082F02LogP0_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F02LogP0 := by
  have hBridge1 : q11EdgeS004G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082F02LogP1_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F02LogP1 := by
  have hBridge1 : q11EdgeS004G008082F02LogP1 = N3.frac (109342678257545910560881) (3490743721655620254967921) := rfl
  have hBridge2 : q11EdgeS004G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt4 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge8 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge10 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (109342678257545910560881 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1 * 3490743721655620254967921 := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogP0 * (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109342678257545910560881 : Int) * 3490743721655620254967921 = (109342678257545910560881 : Int) * 3490743721655620254967921 := rfl
  have hBridge19 : (q11EdgeS004G008082F02LogP0 * (q11EdgeS004G008082F02LogY ^ 2)) = q11EdgeS004G008082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 0 q11EdgeS004G008082F02LogP0 q11EdgeS004G008082F02LogP1 q11EdgeS004G008082F02LogP0_exact hBridge19
theorem q11EdgeS004G008082F02LogP2_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F02LogP2 := by
  have hBridge1 : q11EdgeS004G008082F02LogP2 = N3.frac (11955821288533203203680317205269315408007496161) (12185291730278130418209216493072283740680739062241) := rfl
  have hBridge2 : q11EdgeS004G008082F02LogP1 = N3.frac (109342678257545910560881) (3490743721655620254967921) := rfl
  have hBridge3 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt4 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge8 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge10 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge9.trans hBridge8
  have hInt11 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12185291730278130418209216493072283740680739062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109342678257545910560881 : Int) * (109342678257545910560881 : Int) * (12185291730278130418209216493072283740680739062241 : Int) = (11955821288533203203680317205269315408007496161 : Int) * 3490743721655620254967921 * 3490743721655620254967921 := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogP1 * (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (11955821288533203203680317205269315408007496161) (12185291730278130418209216493072283740680739062241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12185291730278130418209216493072283740680739062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12185291730278130418209216493072283740680739062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11955821288533203203680317205269315408007496161 : Int) * 12185291730278130418209216493072283740680739062241 = (11955821288533203203680317205269315408007496161 : Int) * 12185291730278130418209216493072283740680739062241 := rfl
  have hBridge19 : (q11EdgeS004G008082F02LogP1 * (q11EdgeS004G008082F02LogY ^ 2)) = q11EdgeS004G008082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 1 q11EdgeS004G008082F02LogP1 q11EdgeS004G008082F02LogP2 q11EdgeS004G008082F02LogP1_exact hBridge19
theorem q11EdgeS004G008082F02LogP3_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F02LogP3 := by
  have hBridge1 : q11EdgeS004G008082F02LogP3 = N3.frac (1307281520456804010467034723554176847741364900559429938964903964277841) (42535730604010533412046373649815705481764205090773393166218607863077370961) := rfl
  have hBridge2 : q11EdgeS004G008082F02LogP2 = N3.frac (11955821288533203203680317205269315408007496161) (12185291730278130418209216493072283740680739062241) := rfl
  have hBridge3 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt4 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge8 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge10 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge9.trans hBridge8
  have hInt11 : (12185291730278130418209216493072283740680739062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42535730604010533412046373649815705481764205090773393166218607863077370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11955821288533203203680317205269315408007496161 : Int) * (109342678257545910560881 : Int) * (42535730604010533412046373649815705481764205090773393166218607863077370961 : Int) = (1307281520456804010467034723554176847741364900559429938964903964277841 : Int) * 12185291730278130418209216493072283740680739062241 * 3490743721655620254967921 := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogP2 * (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (1307281520456804010467034723554176847741364900559429938964903964277841) (42535730604010533412046373649815705481764205090773393166218607863077370961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42535730604010533412046373649815705481764205090773393166218607863077370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42535730604010533412046373649815705481764205090773393166218607863077370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1307281520456804010467034723554176847741364900559429938964903964277841 : Int) * 42535730604010533412046373649815705481764205090773393166218607863077370961 = (1307281520456804010467034723554176847741364900559429938964903964277841 : Int) * 42535730604010533412046373649815705481764205090773393166218607863077370961 := rfl
  have hBridge19 : (q11EdgeS004G008082F02LogP2 * (q11EdgeS004G008082F02LogY ^ 2)) = q11EdgeS004G008082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 2 q11EdgeS004G008082F02LogP2 q11EdgeS004G008082F02LogP3 q11EdgeS004G008082F02LogP2_exact hBridge19
theorem q11EdgeS004G008082F02LogP4_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F02LogP4 := by
  have hBridge1 : q11EdgeS004G008082F02LogP4 = N3.frac (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921) (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081) := rfl
  have hBridge2 : q11EdgeS004G008082F02LogP3 = N3.frac (1307281520456804010467034723554176847741364900559429938964903964277841) (42535730604010533412046373649815705481764205090773393166218607863077370961) := rfl
  have hBridge3 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt4 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge8 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge10 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge9.trans hBridge8
  have hInt11 : (42535730604010533412046373649815705481764205090773393166218607863077370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1307281520456804010467034723554176847741364900559429938964903964277841 : Int) * (109342678257545910560881 : Int) * (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 : Int) = (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921 : Int) * 42535730604010533412046373649815705481764205090773393166218607863077370961 * 3490743721655620254967921 := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogP3 * (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921) (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921 : Int) * 148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 = (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921 : Int) * 148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 := rfl
  have hBridge19 : (q11EdgeS004G008082F02LogP3 * (q11EdgeS004G008082F02LogY ^ 2)) = q11EdgeS004G008082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 3 q11EdgeS004G008082F02LogP3 q11EdgeS004G008082F02LogP4 q11EdgeS004G008082F02LogP3_exact hBridge19
theorem q11EdgeS004G008082F02LogP5_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F02LogP5 := by
  have hBridge1 : q11EdgeS004G008082F02LogP5 = N3.frac (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401) (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601) := rfl
  have hBridge2 : q11EdgeS004G008082F02LogP4 = N3.frac (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921) (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081) := rfl
  have hBridge3 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt4 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge8 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge10 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge9.trans hBridge8
  have hInt11 : (148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142941662683343743371066178435118047691758902936643300174461526969589744137316353568429737921 : Int) * (109342678257545910560881 : Int) * (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 : Int) = (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401 : Int) * 148481334551984593469809770815159836380446096833820165204177550951143141812855150193540756071942081 * 3490743721655620254967921 := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogP4 * (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401) (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401 : Int) * 518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 = (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401 : Int) * 518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 := rfl
  have hBridge19 : (q11EdgeS004G008082F02LogP4 * (q11EdgeS004G008082F02LogY ^ 2)) = q11EdgeS004G008082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 4 q11EdgeS004G008082F02LogP4 q11EdgeS004G008082F02LogP5 q11EdgeS004G008082F02LogP4_exact hBridge19
theorem q11EdgeS004G008082F02LogP6_exact : (q11EdgeS004G008082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F02LogP6 := by
  have hBridge1 : q11EdgeS004G008082F02LogP6 = N3.frac (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281) (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521) := rfl
  have hBridge2 : q11EdgeS004G008082F02LogP5 = N3.frac (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401) (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601) := rfl
  have hBridge3 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hInt4 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge8 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge10 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge9.trans hBridge8
  have hInt11 : (518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15629624232383511567605192602125885301750459754499534636654386893666450753833658521109734318265410267739892944868401 : Int) * (109342678257545910560881 : Int) * (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 : Int) = (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281 : Int) * 518310286370387938160425377733123153425838201857142556758361007946833395995715820140497864017462353012144272576418824983601 * 3490743721655620254967921 := rfl
  have hBridge15 : (q11EdgeS004G008082F02LogP5 * (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281) (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281 : Int) * 1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 = (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281 : Int) * 1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 := rfl
  have hBridge19 : (q11EdgeS004G008082F02LogP5 * (q11EdgeS004G008082F02LogY ^ 2)) = q11EdgeS004G008082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02LogY ^ 2) 5 q11EdgeS004G008082F02LogP5 q11EdgeS004G008082F02LogP6 q11EdgeS004G008082F02LogP5_exact hBridge19
def q11EdgeS004G008082F02LogPositive : QI := ⟨((3417281547495 : Rat) / 1099511627776), ((106790048383 : Rat) / 34359738368)⟩
theorem q11EdgeS004G008082F02LogPositive_exact : logPos q11EdgeS004G008082F02LogArgument q11EdgeS004G008082F02LogK = q11EdgeS004G008082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082F02LogArgument q11EdgeS004G008082F02LogK q11EdgeS004G008082F02LogDown q11EdgeS004G008082F02LogUp q11EdgeS004G008082F02LogY q11EdgeS004G008082F02LogH0 q11EdgeS004G008082F02LogP6 q11EdgeS004G008082F02LogPositive
    q11EdgeS004G008082F02LogDown_exact q11EdgeS004G008082F02LogUp_exact q11EdgeS004G008082F02LogY_exact q11EdgeS004G008082F02LogH0_exact q11EdgeS004G008082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F02LogDown = N3.frac (768841583385) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082F02LogUp = N3.frac (384420791693) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082F02LogY = N3.frac (-330670044391) (1868353211161) := rfl
  have hBridge7 : q11EdgeS004G008082F02LogH0 = N3.frac (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268) (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465) := rfl
  have hBridge8 : q11EdgeS004G008082F02LogP6 = N3.frac (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281) (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (768841583385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768841583384 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1868353211161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1868353211160 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-330670044391 : Int) * 1 < (0 : Int) * 1868353211161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330670044390 rfl
  have hBridge16 : q11EdgeS004G008082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082F02LogY) = N3.frac (330670044391) (1868353211161) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-330670044391) (1868353211161))
  have hInt18 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-330670044391 : Int) * (1815057474868617078309015653884326353159170832694553341755964322214140262592559341443509488781352155777643395319033617250340268 : Int) * (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) = (-600185135787021976177222929485444086778274162335860387662362116315561988039381994181427008674159433843996888655512807823391319779414836788 : Int) * 1868353211161 * 1795945142273394205725873933845271726620529369434998959167720892535777717125155316786825098820507053187079904477291228568177465 := rfl
  have hBridge22 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0) = N3.frac (-600185135787021976177222929485444086778274162335860387662362116315561988039381994181427008674159433843996888655512807823391319779414836788) (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-600185135787021976177222929485444086778274162335860387662362116315561988039381994181427008674159433843996888655512807823391319779414836788 : Int) * (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) = (-1200370271574043952354445858970888173556548324671720775324724232631123976078763988362854017348318867687993777311025615646782639558829673576 : Int) * 1 * 3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) = N3.frac (-1200370271574043952354445858970888173556548324671720775324724232631123976078763988362854017348318867687993777311025615646782639558829673576) (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3380389750984261276579277098769472999171464203553854273657712590764942097104799702381764680094894806920413777390873976303476590108277653614098380337738892157881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330670044391 : Int) * (1708984973727853282499552030580134993003980453756117091247606483538717878742039460408466019937081233277820505116653271086809060600643621281 : Int) * (3380389750984261276579277098769472999171464203553854273657712590764942097104799702381764680094894806920413777390873976303476590108277653614098380337738892157881 : Int) = (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * 1868353211161 * 1809288378016958297570291066800139503930577580397902226857708615697533120239060016807108973030769320770825017597152377238767759621890918951606063521 := rfl
  have hBridge32 : ((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) = N3.frac (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871) (3380389750984261276579277098769472999171464203553854273657712590764942097104799702381764680094894806920413777390873976303476590108277653614098380337738892157881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1868353211161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-330670044391 : Int) * (-330670044391 : Int) * (3490743721655620254967921 : Int) = (109342678257545910560881 : Int) * 1868353211161 * 1868353211161 := rfl
  have hBridge37 : (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) = N3.frac (109342678257545910560881) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082F02LogY ^ 2) = (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogY) := pow_two q11EdgeS004G008082F02LogY
  have hBridge39 : (q11EdgeS004G008082F02LogY ^ 2) = N3.frac (109342678257545910560881) (3490743721655620254967921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3490743721655620254967921 - (109342678257545910560881 : Int) * 1) * (3490743721655620254967921 : Int) = (3381401043398074344407040 : Int) * 1 * 3490743721655620254967921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2)) = N3.frac (3381401043398074344407040) (3490743721655620254967921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3380389750984261276579277098769472999171464203553854273657712590764942097104799702381764680094894806920413777390873976303476590108277653614098380337738892157881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3490743721655620254967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3274503756938364712210183525621595091025760978693612929957338420119683055272806386106398167389666030131620478257593013964080580463715207237456882464990890557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3381401043398074344407040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * 3490743721655620254967921 * (3274503756938364712210183525621595091025760978693612929957338420119683055272806386106398167389666030131620478257593013964080580463715207237456882464990890557440 : Int) = (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * 3380389750984261276579277098769472999171464203553854273657712590764942097104799702381764680094894806920413777390873976303476590108277653614098380337738892157881 * (3381401043398074344407040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))) = N3.frac (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871) (3274503756938364712210183525621595091025760978693612929957338420119683055272806386106398167389666030131620478257593013964080580463715207237456882464990890557440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3274503756938364712210183525621595091025760978693612929957338420119683055272806386106398167389666030131620478257593013964080580463715207237456882464990890557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * (1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 : Int) = (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * 1 * 3274503756938364712210183525621595091025760978693612929957338420119683055272806386106398167389666030131620478257593013964080580463715207237456882464990890557440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2)))) = N3.frac (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871) (1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G008082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G008082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((384420791693 : Int) * 1099511627776 - (768841583385 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082F02LogUp - q11EdgeS004G008082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (768841583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (768841583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (768841583385 : Int) = (1 : Int) * 1099511627776 * (768841583385 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082F02LogUp - q11EdgeS004G008082F02LogDown) / q11EdgeS004G008082F02LogDown) = N3.frac (1) (768841583385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1200370271574043952354445858970888173556548324671720775324724232631123976078763988362854017348318867687993777311025615646782639558829673576 : Int) * 1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 - (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * 3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865) * (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 : Int) = (-135297776422690511046862075103225983874991588838289454496901253214537650109819562576874057472167349822366847474346513945627607464384938206557595207319668403684369 : Int) * 3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 * 1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) = N3.frac (-135297776422690511046862075103225983874991588838289454496901253214537650109819562576874057472167349822366847474346513945627607464384938206557595207319668403684369) (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-135297776422690511046862075103225983874991588838289454496901253214537650109819562576874057472167349822366847474346513945627607464384938206557595207319668403684369 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320) * (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 : Int) = (22420149004668094674457406107815709220580427563640460993475491343597929254443759144814585170387156386956619866779368552756608029001342989891929721351425578956681955693772351219 : Int) * 378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogK : Rat) * L2.lo)) = N3.frac (22420149004668094674457406107815709220580427563640460993475491343597929254443759144814585170387156386956619866779368552756608029001342989891929721351425578956681955693772351219) (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1200370271574043952354445858970888173556548324671720775324724232631123976078763988362854017348318867687993777311025615646782639558829673576 : Int) * 1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 + (565110137126141213677261933389547427619398691083231561250639833484247251730855543611141145804809742434949932862653779783630508883355835372159262284871 : Int) * 3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865) * (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 : Int) = (-135297776161609627694584834384330970649020677278127259216448271916742047040097332277218796323820140460544746469399644963081561204347643102447199265382089228073967 : Int) * 3355459873635495072042747617202880710948068973889590789621704049547009293871293837449536881879365506380330158806840208098333186950066686865 * 1637251878469182356105091762810797545512880489346806464978669210059841527636403193053199083694833015065810239128796506982040290231857603618728441232495445278720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) = N3.frac (-135297776161609627694584834384330970649020677278127259216448271916742047040097332277218796323820140460544746469399644963081561204347643102447199265382089228073967) (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (768841583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (75641036785276224852055239441858846602695078607822458682014517504764678576801827519057797666701285296040433047750398622570261408711821287185253984941289571876864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-135297776161609627694584834384330970649020677278127259216448271916742047040097332277218796323820140460544746469399644963081561204347643102447199265382089228073967 : Int) * 768841583385 + (1 : Int) * 378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320) * (75641036785276224852055239441858846602695078607822458682014517504764678576801827519057797666701285296040433047750398622570261408711821287185253984941289571876864 : Int) = (-27059555232223542414981019824771438187882901196677962150978047289716422821705430104933438554687939082902215197720294237238765215291679956493283331910906180858467 : Int) * 378205183926381124260276197209294233013475393039112293410072587523823392884009137595288988333506426480202165238751993112851307043559106435926269924706447859384320 * 768841583385 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogUp - q11EdgeS004G008082F02LogDown) / q11EdgeS004G008082F02LogDown)) = N3.frac (-27059555232223542414981019824771438187882901196677962150978047289716422821705430104933438554687939082902215197720294237238765215291679956493283331910906180858467) (75641036785276224852055239441858846602695078607822458682014517504764678576801827519057797666701285296040433047750398622570261408711821287185253984941289571876864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (75641036785276224852055239441858846602695078607822458682014517504764678576801827519057797666701285296040433047750398622570261408711821287185253984941289571876864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27059555232223542414981019824771438187882901196677962150978047289716422821705430104933438554687939082902215197720294237238765215291679956493283331910906180858467 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 75641036785276224852055239441858846602695078607822458682014517504764678576801827519057797666701285296040433047750398622570261408711821287185253984941289571876864) * (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 : Int) = (22420149009657199879494485001458148081604873361387998890720486341216625418924784363584154217612110993887013399101538331424721588993566698801068116336299026977076573720954591501 : Int) * 75641036785276224852055239441858846602695078607822458682014517504764678576801827519057797666701285296040433047750398622570261408711821287185253984941289571876864 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogUp - q11EdgeS004G008082F02LogDown) / q11EdgeS004G008082F02LogDown)) + ((q11EdgeS004G008082F02LogK : Rat) * L2.hi)) = N3.frac (22420149009657199879494485001458148081604873361387998890720486341216625418924784363584154217612110993887013399101538331424721588993566698801068116336299026977076573720954591501) (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3417281547495 : Int) * 7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 ≤ (22420149004668094674457406107815709220580427563640460993475491343597929254443759144814585170387156386956619866779368552756608029001342989891929721351425578956681955693772351219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139797683501781013525988549023856338448766636211511480963072796359509799503701592232561532276857449166959769280057956320659700026464573883117438331768928786749274785467858944 rfl
  have hInt115 : (22420149004668094674457406107815709220580427563640460993475491343597929254443759144814585170387156386956619866779368552756608029001342989891929721351425578956681955693772351219 : Int) * 1099511627776 < ((3417281547495 : Int)+1) * 7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7073893721344050366560456252483983494114164291811107640780560235939978132396497107628754926110640004145001695387300310754903865104896556562863967397647877613250725214532141055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogK : Rat) * L2.lo))) = N3.frac (3417281547495) 1099511627776 := root129_rdn_cert (3417281547495 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3417281548256 : Int)-1) * 7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 < (22420149009657199879494485001458148081604873361387998890720486341216625418924784363584154217612110993887013399101538331424721588993566698801068116336299026977076573720954591501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3313515136702780932759069202613425600299529035113654656511831828048554109988060665967308671526036383887609217698956593160470284818755386415488814240807377723648101845645131775 rfl
  have hInt119 : (22420149009657199879494485001458148081604873361387998890720486341216625418924784363584154217612110993887013399101538331424721588993566698801068116336299026977076573720954591501 : Int) * 1099511627776 ≤ (3417281548256 : Int) * 7213691404845831380086444801507839832562930928022619121743633032299487931900198699861316458387497453311961464667358267075563565131361130445981405729416806400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3900176268143050447327375598894414232263401892908964465231801204250933821912138033894007786861461069424352246968401673915093280312605744030492591488609428676351898154354868224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogUp - q11EdgeS004G008082F02LogDown) / q11EdgeS004G008082F02LogDown)) + ((q11EdgeS004G008082F02LogK : Rat) * L2.hi))) = N3.frac (3417281548256) 1099511627776 := root129_rup_cert (3417281548256 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082F02LogPositive.lo = N3.frac (3417281547495) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G008082F02LogPositive.hi = N3.frac (106790048383) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3417281547495 : Int) * 1099511627776 = (3417281547495 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogK : Rat) * L2.lo))) = q11EdgeS004G008082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3417281548256 : Int) * 34359738368 = (106790048383 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082F02LogY * q11EdgeS004G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F02LogY) * q11EdgeS004G008082F02LogP6) / ((1 : Rat) - (q11EdgeS004G008082F02LogY ^ 2))))) + ((q11EdgeS004G008082F02LogUp - q11EdgeS004G008082F02LogDown) / q11EdgeS004G008082F02LogDown)) + ((q11EdgeS004G008082F02LogK : Rat) * L2.hi))) = q11EdgeS004G008082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082F02LogValue : QI := ⟨((3417281547495 : Rat) / 1099511627776), ((106790048383 : Rat) / 34359738368)⟩
theorem q11EdgeS004G008082F02LogValue_exact : logI q11EdgeS004G008082F02LogArgument = q11EdgeS004G008082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082F02LogArgument q11EdgeS004G008082F02LogK q11EdgeS004G008082F02LogPositive q11EdgeS004G008082F02LogValue q11EdgeS004G008082F02LogK_exact q11EdgeS004G008082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F02LogArgument = N3.frac (163475728766442347744422146320803725363641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (163475728766442347744422146320803725363641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163475728766442347744422146320803725363640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F02LogPositive.lo = N3.frac (3417281547495) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G008082F02LogPositive.hi = N3.frac (106790048383) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G008082F02LogValue.lo = N3.frac (3417281547495) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G008082F02LogValue.hi = N3.frac (106790048383) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3417281547495 : Int) * 1099511627776 = (3417281547495 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G008082F02LogPositive.lo = q11EdgeS004G008082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106790048383 : Int) * 34359738368 = (106790048383 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G008082F02LogPositive.hi = q11EdgeS004G008082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082F02AtanMagnitude : Rat := ((400580766043932996629 : Rat) / 54870562618750000000)
def q11EdgeS004G008082F02AtanReduced : Rat := ((54870562618750000000 : Rat) / 400580766043932996629)
def q11EdgeS004G008082F02AtanRatio : Rat := ((-181098515568932996629 : Rat) / 1657193626794481986516)
def q11EdgeS004G008082F02AtanDown : Rat := ((-120154893443 : Rat) / 1099511627776)
def q11EdgeS004G008082F02AtanUp : Rat := ((-60077446721 : Rat) / 549755813888)
def q11EdgeS004G008082F02AtanIndex : Nat := 1
theorem q11EdgeS004G008082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082F02AtanArgument = q11EdgeS004G008082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082F02AtanArgument = N3.frac (400580766043932996629) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (400580766043932996629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400580766043932996629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082F02AtanMagnitude = N3.frac (400580766043932996629) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (400580766043932996629 : Int) * 54870562618750000000 = (400580766043932996629 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082F02AtanArgument = q11EdgeS004G008082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082F02AtanMagnitude = q11EdgeS004G008082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G008082F02AtanMagnitude = N3.frac (400580766043932996629) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (400580766043932996629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345710203425182996628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (400580766043932996629 : Int) = (54870562618750000000 : Int) * 1 * (400580766043932996629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082F02AtanMagnitude) = N3.frac (54870562618750000000) (400580766043932996629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082F02AtanReduced = N3.frac (54870562618750000000) (400580766043932996629) := rfl
  have hInt14 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 400580766043932996629 = (54870562618750000000 : Int) * 400580766043932996629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082F02AtanMagnitude) = q11EdgeS004G008082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082F02AtanIndex_exact : atIdx q11EdgeS004G008082F02AtanReduced = q11EdgeS004G008082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G008082F02AtanReduced = N3.frac (54870562618750000000) (400580766043932996629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (400580766043932996629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400580766043932996628 rfl
  have hInt12 : (1 : Int) * 400580766043932996629 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38383734906067003371 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (400580766043932996629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400580766043932996628 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54870562618750000000 : Int) * 8 < (3 : Int) * 400580766043932996629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762777797181798989886 rfl
  have hBridge25 : q11EdgeS004G008082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082F02AtanIndex]
theorem q11EdgeS004G008082F02AtanRatio_exact : (q11EdgeS004G008082F02AtanReduced - (q11EdgeS004G008082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082F02AtanReduced * ((q11EdgeS004G008082F02AtanIndex : Rat) / 4)) = q11EdgeS004G008082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G008082F02AtanReduced = N3.frac (54870562618750000000) (400580766043932996629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1602323064175731986516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 4 - (1 : Int) * 400580766043932996629) * (1602323064175731986516 : Int) = (-181098515568932996629 : Int) * 400580766043932996629 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082F02AtanReduced - ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-181098515568932996629) (1602323064175731986516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (400580766043932996629 : Int) = (13717640654687500000 : Int) * 400580766043932996629 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082F02AtanReduced * ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13717640654687500000) (400580766043932996629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 400580766043932996629 + (13717640654687500000 : Int) * 1) * (400580766043932996629 : Int) = (414298406698620496629 : Int) * 1 * 400580766043932996629 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082F02AtanReduced * ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (414298406698620496629) (400580766043932996629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1602323064175731986516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (400580766043932996629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1657193626794481986516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (414298406698620496629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-181098515568932996629 : Int) * 400580766043932996629 * (1657193626794481986516 : Int) = (-181098515568932996629 : Int) * 1602323064175731986516 * (414298406698620496629 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F02AtanReduced - ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F02AtanReduced * ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-181098515568932996629) (1657193626794481986516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082F02AtanRatio = N3.frac (-181098515568932996629) (1657193626794481986516) := rfl
  have hInt35 : (1657193626794481986516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1657193626794481986516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-181098515568932996629 : Int) * 1657193626794481986516 = (-181098515568932996629 : Int) * 1657193626794481986516 := rfl
  have hBridge38 : ((q11EdgeS004G008082F02AtanReduced - ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F02AtanReduced * ((q11EdgeS004G008082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082F02AtanDown_exact : rdn q11EdgeS004G008082F02AtanRatio = q11EdgeS004G008082F02AtanDown := by
  have hBridge1 : q11EdgeS004G008082F02AtanRatio = N3.frac (-181098515568932996629) (1657193626794481986516) := rfl
  have hInt2 : 0 < (1657193626794481986516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120154893443 : Int) * 1657193626794481986516 ≤ (-181098515568932996629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894894891183632047484 rfl
  have hInt4 : (-181098515568932996629 : Int) * 1099511627776 < ((-120154893443 : Int)+1) * 1657193626794481986516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762298735610849939031 rfl
  have hBridge5 : (rdn q11EdgeS004G008082F02AtanRatio) = N3.frac (-120154893443) 1099511627776 := root129_rdn_cert (-120154893443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120154893443 : Int) * 1099511627776 = (-120154893443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082F02AtanRatio) = q11EdgeS004G008082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082F02AtanUp_exact : rup q11EdgeS004G008082F02AtanRatio = q11EdgeS004G008082F02AtanUp := by
  have hBridge1 : q11EdgeS004G008082F02AtanRatio = N3.frac (-181098515568932996629) (1657193626794481986516) := rfl
  have hInt2 : 0 < (1657193626794481986516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120154893442 : Int)-1) * 1657193626794481986516 < (-181098515568932996629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894894891183632047483 rfl
  have hInt4 : (-181098515568932996629 : Int) * 1099511627776 ≤ (-120154893442 : Int) * 1657193626794481986516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 762298735610849939032 rfl
  have hBridge5 : (rup q11EdgeS004G008082F02AtanRatio) = N3.frac (-120154893442) 1099511627776 := root129_rup_cert (-120154893442 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F02AtanUp = N3.frac (-60077446721) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120154893442 : Int) * 549755813888 = (-60077446721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082F02AtanRatio) = q11EdgeS004G008082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082F02AtanH0 : Rat := ((8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G008082F02AtanH1 : Rat := ((2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G008082F02AtanH2 : Rat := ((1214076585553748188370580549842356971877869612098102466269024813949864457213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G008082F02AtanH3 : Rat := ((143357873707073937539887983784912972192361194016239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082F02AtanH4 : Rat := ((13168249229996232762219695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F02AtanP1 : Rat := ((14437198418298684394249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082F02AtanP2 : Rat := ((208432698169326034452355114563531892064274001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082F02AtanP3 : Rat := ((3009184220331920914916144554183818384447728882762940948162644620249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082F02AtanP4 : Rat := ((43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082F02AtanP5 : Rat := ((627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082F02AtanP6 : Rat := ((9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082F02AtanH6_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 6 0 = q11EdgeS004G008082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082F02AtanH5_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 5 1 = q11EdgeS004G008082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14437198418298684394249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH6)) = q11EdgeS004G008082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F02AtanDown ^ 2) 5 0 q11EdgeS004G008082F02AtanH6 q11EdgeS004G008082F02AtanH5 q11EdgeS004G008082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b66c0a358c86e615 : q11EdgeS004G008082F02AtanH4 = N3.frac (13168249229996232762219695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanH4_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 4 2 = q11EdgeS004G008082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH4 = N3.frac (13168249229996232762219695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b66c0a358c86e615
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14437198418298684394249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14437198418298684394249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH5) = N3.frac (-14437198418298684394249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14437198418298684394249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168249229996232762219695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH5)) = N3.frac (13168249229996232762219695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168249229996232762219695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168249229996232762219695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH5)) = q11EdgeS004G008082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F02AtanDown ^ 2) 4 1 q11EdgeS004G008082F02AtanH5 q11EdgeS004G008082F02AtanH4 q11EdgeS004G008082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73bf2967bce17c44 : q11EdgeS004G008082F02AtanH3 = N3.frac (143357873707073937539887983784912972192361194016239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanH3_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 3 3 = q11EdgeS004G008082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH3 = N3.frac (143357873707073937539887983784912972192361194016239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73bf2967bce17c44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F02AtanH4 = N3.frac (13168249229996232762219695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b66c0a358c86e615
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14437198418298684394249 : Int) * (13168249229996232762219695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-190112626955064480325259236285578107653732534055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH4) = N3.frac (-190112626955064480325259236285578107653732534055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-190112626955064480325259236285578107653732534055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143357873707073937539887983784912972192361194016239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH4)) = N3.frac (143357873707073937539887983784912972192361194016239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143357873707073937539887983784912972192361194016239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143357873707073937539887983784912972192361194016239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH4)) = q11EdgeS004G008082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F02AtanDown ^ 2) 3 2 q11EdgeS004G008082F02AtanH4 q11EdgeS004G008082F02AtanH3 q11EdgeS004G008082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0455b8cb97884f7 : q11EdgeS004G008082F02AtanH2 = N3.frac (1214076585553748188370580549842356971877869612098102466269024813949864457213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanH2_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 2 4 = q11EdgeS004G008082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH2 = N3.frac (1214076585553748188370580549842356971877869612098102466269024813949864457213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0455b8cb97884f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F02AtanH3 = N3.frac (143357873707073937539887983784912972192361194016239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73bf2967bce17c44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14437198418298684394249 : Int) * (143357873707073937539887983784912972192361194016239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2069686067534430406128923634497111918115345687340294341849656709184209511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH3) = N3.frac (-2069686067534430406128923634497111918115345687340294341849656709184209511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2069686067534430406128923634497111918115345687340294341849656709184209511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214076585553748188370580549842356971877869612098102466269024813949864457213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH3)) = N3.frac (1214076585553748188370580549842356971877869612098102466269024813949864457213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214076585553748188370580549842356971877869612098102466269024813949864457213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214076585553748188370580549842356971877869612098102466269024813949864457213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH3)) = q11EdgeS004G008082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F02AtanDown ^ 2) 2 3 q11EdgeS004G008082F02AtanH3 q11EdgeS004G008082F02AtanH2 q11EdgeS004G008082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_52486f103ee2f170 : q11EdgeS004G008082F02AtanH1 = N3.frac (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanH1_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 1 5 = q11EdgeS004G008082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH1 = N3.frac (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52486f103ee2f170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F02AtanH2 = N3.frac (1214076585553748188370580549842356971877869612098102466269024813949864457213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0455b8cb97884f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14437198418298684394249 : Int) * (1214076585553748188370580549842356971877869612098102466269024813949864457213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17527864560650040728642127013800594221648575397580761999919189743459624104616517479492320083768037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH2) = N3.frac (-17527864560650040728642127013800594221648575397580761999919189743459624104616517479492320083768037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17527864560650040728642127013800594221648575397580761999919189743459624104616517479492320083768037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH2)) = N3.frac (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH2)) = q11EdgeS004G008082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F02AtanDown ^ 2) 1 4 q11EdgeS004G008082F02AtanH2 q11EdgeS004G008082F02AtanH1 q11EdgeS004G008082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc2198bd625f2e08 : q11EdgeS004G008082F02AtanH0 = N3.frac (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanH0_exact : hsum (-q11EdgeS004G008082F02AtanDown ^ 2) 0 6 = q11EdgeS004G008082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge8 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (-14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F02AtanH0 = N3.frac (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc2198bd625f2e08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F02AtanH1 = N3.frac (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52486f103ee2f170
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14437198418298684394249 : Int) * (2449537161928001104437607943612032098144475147924353187288913867291204159172023317797028890327977243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35364454039750785898289765818050212927548947697356014895644585095215356317118364522326461902607277349019166111762912075507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH1) = N3.frac (-35364454039750785898289765818050212927548947697356014895644585095215356317118364522326461902607277349019166111762912075507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35364454039750785898289765818050212927548947697356014895644585095215356317118364522326461902607277349019166111762912075507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH1)) = N3.frac (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F02AtanDown ^ 2)) * q11EdgeS004G008082F02AtanH1)) = q11EdgeS004G008082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F02AtanDown ^ 2) 0 5 q11EdgeS004G008082F02AtanH1 q11EdgeS004G008082F02AtanH0 q11EdgeS004G008082F02AtanH1_exact hBridge33
theorem q11EdgeS004G008082F02AtanP0_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c6f403f1a3a660f : q11EdgeS004G008082F02AtanP1 = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanP1_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP1 = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c6f403f1a3a660f
  have hBridge2 : q11EdgeS004G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge10 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14437198418298684394249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02AtanP0 * (q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14437198418298684394249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14437198418298684394249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F02AtanP0 * (q11EdgeS004G008082F02AtanDown ^ 2)) = q11EdgeS004G008082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02AtanDown ^ 2) 0 q11EdgeS004G008082F02AtanP0 q11EdgeS004G008082F02AtanP1 q11EdgeS004G008082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4905450fc6c00d66 : q11EdgeS004G008082F02AtanP2 = N3.frac (208432698169326034452355114563531892064274001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanP2_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP2 = N3.frac (208432698169326034452355114563531892064274001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4905450fc6c00d66
  have hBridge2 : q11EdgeS004G008082F02AtanP1 = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c6f403f1a3a660f
  have hBridge3 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge10 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14437198418298684394249 : Int) * (14437198418298684394249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (208432698169326034452355114563531892064274001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02AtanP1 * (q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (208432698169326034452355114563531892064274001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208432698169326034452355114563531892064274001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (208432698169326034452355114563531892064274001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F02AtanP1 * (q11EdgeS004G008082F02AtanDown ^ 2)) = q11EdgeS004G008082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02AtanDown ^ 2) 1 q11EdgeS004G008082F02AtanP1 q11EdgeS004G008082F02AtanP2 q11EdgeS004G008082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eaf3d3dce078be19 : q11EdgeS004G008082F02AtanP3 = N3.frac (3009184220331920914916144554183818384447728882762940948162644620249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanP3_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP3 = N3.frac (3009184220331920914916144554183818384447728882762940948162644620249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eaf3d3dce078be19
  have hBridge2 : q11EdgeS004G008082F02AtanP2 = N3.frac (208432698169326034452355114563531892064274001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4905450fc6c00d66
  have hBridge3 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge10 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208432698169326034452355114563531892064274001 : Int) * (14437198418298684394249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3009184220331920914916144554183818384447728882762940948162644620249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02AtanP2 * (q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (3009184220331920914916144554183818384447728882762940948162644620249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3009184220331920914916144554183818384447728882762940948162644620249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3009184220331920914916144554183818384447728882762940948162644620249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F02AtanP2 * (q11EdgeS004G008082F02AtanDown ^ 2)) = q11EdgeS004G008082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02AtanDown ^ 2) 2 q11EdgeS004G008082F02AtanP2 q11EdgeS004G008082F02AtanP3 q11EdgeS004G008082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dfededf48d120d22 : q11EdgeS004G008082F02AtanP4 = N3.frac (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanP4_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP4 = N3.frac (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfededf48d120d22
  have hBridge2 : q11EdgeS004G008082F02AtanP3 = N3.frac (3009184220331920914916144554183818384447728882762940948162644620249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eaf3d3dce078be19
  have hBridge3 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge10 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3009184220331920914916144554183818384447728882762940948162644620249 : Int) * (14437198418298684394249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02AtanP3 * (q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F02AtanP3 * (q11EdgeS004G008082F02AtanDown ^ 2)) = q11EdgeS004G008082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02AtanDown ^ 2) 3 q11EdgeS004G008082F02AtanP3 q11EdgeS004G008082F02AtanP4 q11EdgeS004G008082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_273da98c19e62e11 : q11EdgeS004G008082F02AtanP5 = N3.frac (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanP5_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP5 = N3.frac (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_273da98c19e62e11
  have hBridge2 : q11EdgeS004G008082F02AtanP4 = N3.frac (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfededf48d120d22
  have hBridge3 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge10 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43444189666145368433761963908512240565944981182674638229592983472722790784010931204548001 : Int) * (14437198418298684394249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02AtanP4 * (q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F02AtanP4 * (q11EdgeS004G008082F02AtanDown ^ 2)) = q11EdgeS004G008082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02AtanDown ^ 2) 4 q11EdgeS004G008082F02AtanP4 q11EdgeS004G008082F02AtanP5 q11EdgeS004G008082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_588f07b341bc47e1 : q11EdgeS004G008082F02AtanP6 = N3.frac (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanP6_exact : (q11EdgeS004G008082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G008082F02AtanP6 = N3.frac (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_588f07b341bc47e1
  have hBridge2 : q11EdgeS004G008082F02AtanP5 = N3.frac (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_273da98c19e62e11
  have hBridge3 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120154893443 : Int) * (-120154893443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14437198418298684394249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F02AtanDown ^ 2) = (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanDown) := pow_two q11EdgeS004G008082F02AtanDown
  have hBridge10 : (q11EdgeS004G008082F02AtanDown ^ 2) = N3.frac (14437198418298684394249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (627212386332341962784006658041961134302566886033791097699811019709554819313838470861026299223687249592528846249 : Int) * (14437198418298684394249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F02AtanP5 * (q11EdgeS004G008082F02AtanDown ^ 2)) = N3.frac (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F02AtanP5 * (q11EdgeS004G008082F02AtanDown ^ 2)) = q11EdgeS004G008082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F02AtanDown ^ 2) 5 q11EdgeS004G008082F02AtanP5 q11EdgeS004G008082F02AtanP6 q11EdgeS004G008082F02AtanP5_exact hBridge19
def q11EdgeS004G008082F02AtanSeries : QI := ⟨((-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959 : Rat) / (3465 * 2 ^ 520)), ((-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G008082F02AtanShifted : QI := ⟨((154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473 : Rat) / (330448150634765625 * 2 ^ 520)), ((154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G008082F02AtanPositive : QI := ⟨((1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G008082F02AtanValue : QI := ⟨((1577431925765 : Rat) / 1099511627776), ((1577431925767 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_24a07999123176df : q11EdgeS004G008082F02AtanSeries.lo = N3.frac (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a1e0150c9f1bdbd : q11EdgeS004G008082F02AtanSeries.hi = N3.frac (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanSeries_exact : atser q11EdgeS004G008082F02AtanRatio = q11EdgeS004G008082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082F02AtanRatio q11EdgeS004G008082F02AtanDown q11EdgeS004G008082F02AtanUp q11EdgeS004G008082F02AtanH0 q11EdgeS004G008082F02AtanP6 q11EdgeS004G008082F02AtanSeries
    q11EdgeS004G008082F02AtanDown_exact q11EdgeS004G008082F02AtanUp_exact q11EdgeS004G008082F02AtanH0_exact q11EdgeS004G008082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F02AtanDown = N3.frac (-120154893443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082F02AtanUp = N3.frac (-60077446721) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082F02AtanH0 = N3.frac (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc2198bd625f2e08
  have hBridge7 : q11EdgeS004G008082F02AtanP6 = N3.frac (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_588f07b341bc47e1
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120154893443 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120154893442 rfl
  have hBridge11 : q11EdgeS004G008082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-120154893443 : Int) * (8912131373531387477259470165172385931624881624455903457062590085318128653971236374869394687213070308576385324773807152472333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1070836195536681092946056223358925641340459935433987822735650837482988027174078925409397721683996777563862707724305746482744425620612519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanH0) = N3.frac (-1070836195536681092946056223358925641340459935433987822735650837482988027174078925409397721683996777563862707724305746482744425620612519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082F02AtanDown) = N3.frac (120154893443) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120154893443) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120154893443 : Int) * (9055189671894630759017421125136532996052950226209398255695004204811228488545747998146560474500770265590113848782197384599941420822001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1088025350132653490773568446671437290967195774015972993218183298136530106971140296748030535310595569883402939014663542061999250602909551625039443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) = N3.frac (1088025350132653490773568446671437290967195774015972993218183298136530106971140296748030535310595569883402939014663542061999250602909551625039443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1088025350132653490773568446671437290967195774015972993218183298136530106971140296748030535310595569883402939014663542061999250602909551625039443 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (83694257702511806982582188205495176228245828770459461016783330625886931305472330519079271946968889991030995308820272466307634661762273201926111 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) / (13 : Rat)) = N3.frac (83694257702511806982582188205495176228245828770459461016783330625886931305472330519079271946968889991030995308820272466307634661762273201926111) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1070836195536681092946056223358925641340459935433987822735650837482988027174078925409397721683996777563862707724305746482744425620612519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (83694257702511806982582188205495176228245828770459461016783330625886931305472330519079271946968889991030995308820272466307634661762273201926111 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanH0) - (((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) / (13 : Rat))) = N3.frac (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1070836195536681092946056223358925641340459935433987822735650837482988027174078925409397721683996777563862707724305746482744425620612519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (83694257702511806982582188205495176228245828770459461016783330625886931305472330519079271946968889991030995308820272466307634661762273201926111 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1294561525361903501336898547311204535248413916546809793835159769548837324380747058258502826571179346578480975456001805065244884041049763260125092157446298242729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanH0) + (((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) / (13 : Rat))) = N3.frac (-1294561525361903501336898547311204535248413916546809793835159769548837324380747058258502826571179346578480975456001805065244884041049763260125092157446298242729) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60077446721 : Int) * 1099511627776 - (-120154893443 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G008082F02AtanUp - q11EdgeS004G008082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1294561525361903501336898547311204535248413916546809793835159769548837324380747058258502826571179346578480975456001805065244884041049763260125092157446298242729 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanH0) + (((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F02AtanUp - q11EdgeS004G008082F02AtanDown)) = N3.frac (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082F02AtanSeries.lo = N3.frac (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24a07999123176df
  have hBridge53 : q11EdgeS004G008082F02AtanSeries.hi = N3.frac (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a1e0150c9f1bdbd
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanH0) - (((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) / (13 : Rat))) = q11EdgeS004G008082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082F02AtanDown * q11EdgeS004G008082F02AtanH0) + (((-q11EdgeS004G008082F02AtanDown) * q11EdgeS004G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F02AtanUp - q11EdgeS004G008082F02AtanDown)) = q11EdgeS004G008082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0e7c8c34afb56874 : q11EdgeS004G008082F02AtanShifted.lo = N3.frac (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b72c6e6f9bdd1df2 : q11EdgeS004G008082F02AtanShifted.hi = N3.frac (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanShifted_exact : atanS q11EdgeS004G008082F02AtanReduced = q11EdgeS004G008082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082F02AtanReduced q11EdgeS004G008082F02AtanRatio q11EdgeS004G008082F02AtanIndex q11EdgeS004G008082F02AtanSeries q11EdgeS004G008082F02AtanShifted
    q11EdgeS004G008082F02AtanIndex_exact q11EdgeS004G008082F02AtanRatio_exact q11EdgeS004G008082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082F02AtanSeries.lo = N3.frac (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24a07999123176df
  have hBridge9 : q11EdgeS004G008082F02AtanSeries.hi = N3.frac (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a1e0150c9f1bdbd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1294561525362483502542776954133593829812677998118071537428539053613683632861984454692449749821676565933073469863639649862735008529241275168331104710735646191959 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082F02AtanSeries.lo) = N3.frac (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1294561525351086642610053634229467300847180595297390901270825644511110345515645145183492338697462485931365975775933004748909210092717036024396358248860002782889 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082F02AtanSeries.hi) = N3.frac (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082F02AtanShifted.lo = N3.frac (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e7c8c34afb56874
  have hBridge21 : q11EdgeS004G008082F02AtanShifted.hi = N3.frac (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b72c6e6f9bdd1df2
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082F02AtanSeries.lo) = q11EdgeS004G008082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082F02AtanSeries.hi) = q11EdgeS004G008082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e1dccb0f7c8c9d48 : q11EdgeS004G008082F02AtanPositive.lo = N3.frac (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e224ba56fdd3094 : q11EdgeS004G008082F02AtanPositive.hi = N3.frac (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F02AtanPositive_exact : atanP q11EdgeS004G008082F02AtanMagnitude = q11EdgeS004G008082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082F02AtanMagnitude q11EdgeS004G008082F02AtanReduced q11EdgeS004G008082F02AtanShifted q11EdgeS004G008082F02AtanPositive
    q11EdgeS004G008082F02AtanReduced_exact q11EdgeS004G008082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F02AtanMagnitude = N3.frac (400580766043932996629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (400580766043932996629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345710203425182996628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082F02AtanShifted.lo = N3.frac (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e7c8c34afb56874
  have hBridge24 : q11EdgeS004G008082F02AtanShifted.hi = N3.frac (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b72c6e6f9bdd1df2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (154403103488997014750686887055272464099855393152046414125108452555649883916815376484591073028190609839790279556382582559089631381576550845170100254717351381614832796012538791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F02AtanShifted.hi) = N3.frac (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (154403103487910125487866658116551847603968620129442648288816948418842457407922256158068692365779210168015209056714596152112728405016366336175675992642436298694704068287632473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F02AtanShifted.lo) = N3.frac (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082F02AtanPositive.lo = N3.frac (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1dccb0f7c8c9d48
  have hBridge46 : q11EdgeS004G008082F02AtanPositive.hi = N3.frac (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e224ba56fdd3094
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F02AtanShifted.hi) = q11EdgeS004G008082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F02AtanShifted.lo) = q11EdgeS004G008082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082F02AtanValue_exact : atanI q11EdgeS004G008082F02AtanArgument = q11EdgeS004G008082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082F02AtanArgument q11EdgeS004G008082F02AtanMagnitude q11EdgeS004G008082F02AtanPositive q11EdgeS004G008082F02AtanValue
    q11EdgeS004G008082F02AtanMagnitude_exact q11EdgeS004G008082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F02AtanArgument = N3.frac (400580766043932996629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (400580766043932996629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400580766043932996629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F02AtanPositive.lo = N3.frac (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1dccb0f7c8c9d48
  have hBridge10 : q11EdgeS004G008082F02AtanPositive.hi = N3.frac (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e224ba56fdd3094
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1577431925765 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 788895484856604441629554948626862846045063995996331206007737398261678410572318534599073168374586353324167482240914723738280861350332449163472899250813811451765938243453845504 rfl
  have hInt13 : (1627240971777195056785695315088219724894716361765794090327797880265320666405084750639147846025646878736107937828067655472466462115325918032299420666714567398653237952614077529 : Int) * 1099511627776 < ((1577431925765 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 345334360779408716330015281323900260198002472957590743548223060783631949881901198667979918616339437128614753809284840866412918042816839529505435558904972548234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS004G008082F02AtanPositive.lo) = N3.frac (1577431925765) 1099511627776 := root129_rdn_cert (1577431925765 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1577431925767 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 849713028031812399780540903534209126125678599964219111118804709332582943980561075565365460137770842238483376091921736264555085313308550525347169888545582308716702187957256191 rfl
  have hInt17 : (1627240971778281946054186693255120407180400985938151671695304716746897702661757673260896778490329377074218273762690270831707276272137100364317313825755228925038258354387577767 : Int) * 1099511627776 ≤ (1577431925767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284516817604200758179029326416553980117387868989702838437155749712727416473658657701687626853154948214298859958277828340138694079840738167631164921173201691283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS004G008082F02AtanPositive.hi) = N3.frac (1577431925767) 1099511627776 := root129_rup_cert (1577431925767 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082F02AtanValue.lo = N3.frac (1577431925765) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082F02AtanValue.hi = N3.frac (1577431925767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577431925765 : Int) * 1099511627776 = (1577431925765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082F02AtanPositive.lo) = q11EdgeS004G008082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577431925767 : Int) * 1099511627776 = (1577431925767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082F02AtanPositive.hi) = q11EdgeS004G008082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082F02 : EV := ⟨⟨((3867382815885 : Rat) / 1099511627776), ((1933691408835 : Rat) / 549755813888)⟩, ⟨((3417281547495 : Rat) / 2199023255552), ((106790048383 : Rat) / 68719476736)⟩, ⟨((1577431925765 : Rat) / 1099511627776), ((1577431925767 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082F02AtU_exact : edge q11EdgeS004G008082F02U q11EdgeS004G008082Y = q11EdgeS004G008082F02 := by
  refine q11Edge082_exact q11EdgeS004G008082F02U q11EdgeS004G008082Y q11EdgeS004G008082F02LogArgument q11EdgeS004G008082F02AtanArgument q11EdgeS004G008082F02LogValue q11EdgeS004G008082F02AtanValue q11EdgeS004G008082F02
    q11EdgeS004G008082F02LogArgument_exact q11EdgeS004G008082F02AtanArgument_exact q11EdgeS004G008082F02LogValue_exact q11EdgeS004G008082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F02U = N3.frac (400580766043932996629) (85473823748375605000) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (85473823748375605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85473823748375604999 rfl
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (400580766043932996629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400580766043932996629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082F02LogValue.lo = N3.frac (3417281547495) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G008082F02LogValue.hi = N3.frac (106790048383) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3417281547495 : Int) * (2199023255552 : Int) = (3417281547495 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) = N3.frac (3417281547495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (106790048383 : Int) * (68719476736 : Int) = (106790048383 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) = N3.frac (106790048383) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082F02AtanValue.lo = N3.frac (1577431925765) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082F02AtanValue.hi = N3.frac (1577431925767) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3417281547495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1218258291943 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) - (1 : Rat)) = N3.frac (1218258291943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (400580766043932996629 : Int) * (1218258291943 : Int) * (187958926163630774578797608960000 : Int) = (488010839825900305771183116860147 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) - (1 : Rat))) = N3.frac (488010839825900305771183116860147) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1577431925765 : Int) * (1174743288522692341117485056 : Int) = (1081932215743797924963671875 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.lo) = N3.frac (1081932215743797924963671875) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((488010839825900305771183116860147 : Int) * 1174743288522692341117485056 + (1081932215743797924963671875 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (661119994344907973765370616860147 : Int) * 187958926163630774578797608960000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.lo)) = N3.frac (661119994344907973765370616860147) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((106790048383 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (38070571647 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) - (1 : Rat)) = N3.frac (38070571647) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345512731918438923858083840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (400580766043932996629 : Int) * (38070571647 : Int) * (345512731918438923858083840000 : Int) = (897078750240335052813632586939 : Int) * 85473823748375605000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) - (1 : Rat))) = N3.frac (897078750240335052813632586939) (345512731918438923858083840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1577431925767 : Int) * (1174743288522692341117485056 : Int) = (1081932215745169689029140625 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.hi) = N3.frac (1081932215745169689029140625) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345512731918438923858083840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5873716442613461705587425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((897078750240335052813632586939 : Int) * 1174743288522692341117485056 + (1081932215745169689029140625 : Int) * 345512731918438923858083840000) * (5873716442613461705587425280000 : Int) = (20659999832811544342977457102963 : Int) * 345512731918438923858083840000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.hi)) = N3.frac (20659999832811544342977457102963) (5873716442613461705587425280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3867382815885 : Int) * 187958926163630774578797608960000 ≤ (661119994344907973765370616860147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6495745690579086591551783043072 rfl
  have hInt80 : (661119994344907973765370616860147 : Int) * 1099511627776 < ((3867382815885 : Int)+1) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181463180473051687987245825916927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.lo))) = N3.frac (3867382815885) 1099511627776 := root129_rdn_cert (3867382815885 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5873716442613461705587425280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3867382817670 : Int)-1) * 5873716442613461705587425280000 < (20659999832811544342977457102963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3324302006820993570660090380287 rfl
  have hInt84 : (20659999832811544342977457102963 : Int) * 1099511627776 ≤ (3867382817670 : Int) * 5873716442613461705587425280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2549414435792468134927334899712 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.hi))) = N3.frac (3867382817670) 1099511627776 := root129_rup_cert (3867382817670 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082F02.g.lo = N3.frac (3867382815885) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3867382815885 : Int) * 1099511627776 = (3867382815885 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.lo))) = q11EdgeS004G008082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082F02.g.hi = N3.frac (1933691408835) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3867382817670 : Int) * 549755813888 = (1933691408835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F02AtanValue.hi))) = q11EdgeS004G008082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082F02.l.lo = N3.frac (3417281547495) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3417281547495 : Int) * 2199023255552 = (3417281547495 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.lo) = q11EdgeS004G008082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082F02.l.hi = N3.frac (106790048383) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (106790048383 : Int) * 68719476736 = (106790048383 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F02LogValue.hi) = q11EdgeS004G008082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082F02.a.lo = N3.frac (1577431925765) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577431925765 : Int) * 1099511627776 = (1577431925765 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082F02AtanValue.lo = q11EdgeS004G008082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082F02.a.hi = N3.frac (1577431925767) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1577431925767 : Int) * 1099511627776 = (1577431925767 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082F02AtanValue.hi = q11EdgeS004G008082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082F02_exact : edge (q11EdgeS004G008082X + frequencyEdge 2) q11EdgeS004G008082Y = q11EdgeS004G008082F02 := by
  rw [q11EdgeS004G008082F02U_exact]
  exact q11EdgeS004G008082F02AtU_exact

end Li2Lean.P0.Q11Data
end
