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
def q11EdgeS004G008082F00U : Rat := ((229633118547181786629 : Rat) / 85473823748375605000)
def q11EdgeS004G008082F00LogArgument : Rat := ((55742147775802208710115428562504483183641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082F00AtanArgument : Rat := ((229633118547181786629 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082F00U_exact : q11EdgeS004G008082X + frequencyEdge 0 = q11EdgeS004G008082F00U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 2 + (1 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (229633118547181786629 : Int) * 85473823748375605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G008082X + frequencyEdge 0) = N3.frac (229633118547181786629) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082F00U = N3.frac (229633118547181786629) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (229633118547181786629 : Int) * 85473823748375605000 = (229633118547181786629 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X + frequencyEdge 0) = q11EdgeS004G008082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082F00LogArgument_exact : q11EdgeS004G008082F00U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082F00LogArgument := by
  have hBridge1 : q11EdgeS004G008082F00U = N3.frac (229633118547181786629) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229633118547181786629 : Int) * (229633118547181786629 : Int) * (7305774546168377558641876159116025000000 : Int) = (52731369133704043852263866062504483183641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082F00U * q11EdgeS004G008082F00U) = N3.frac (52731369133704043852263866062504483183641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00U ^ 2) = (q11EdgeS004G008082F00U * q11EdgeS004G008082F00U) := pow_two q11EdgeS004G008082F00U
  have hBridge8 : (q11EdgeS004G008082F00U ^ 2) = N3.frac (52731369133704043852263866062504483183641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52731369133704043852263866062504483183641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (55742147775802208710115428562504483183641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082F00U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (55742147775802208710115428562504483183641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082F00LogArgument = N3.frac (55742147775802208710115428562504483183641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55742147775802208710115428562504483183641 : Int) * 7305774546168377558641876159116025000000 = (55742147775802208710115428562504483183641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082F00U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082F00AtanArgument_exact : q11EdgeS004G008082F00U / q11EdgeS004G008082Y = q11EdgeS004G008082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G008082F00U = N3.frac (229633118547181786629) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229633118547181786629 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (229633118547181786629 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082F00U / q11EdgeS004G008082Y) = N3.frac (229633118547181786629) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082F00AtanArgument = N3.frac (229633118547181786629) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229633118547181786629 : Int) * 54870562618750000000 = (229633118547181786629 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082F00U / q11EdgeS004G008082Y) = q11EdgeS004G008082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082F00LogK : Int := 3
def q11EdgeS004G008082F00LogDown : Rat := ((1048642057891 : Rat) / 1099511627776)
def q11EdgeS004G008082F00LogUp : Rat := ((262160514473 : Rat) / 274877906944)
def q11EdgeS004G008082F00LogY : Rat := ((-50869569885 : Rat) / 2148153685667)
theorem q11EdgeS004G008082F00LogK_exact : logRed q11EdgeS004G008082F00LogArgument = q11EdgeS004G008082F00LogK := by
  have hBridge1 : q11EdgeS004G008082F00LogArgument = N3.frac (55742147775802208710115428562504483183641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2692526333787704004753588620826261681961 : Int) * 55742147775802208710115428562504483183641 + (-20543639807082277333634395960079843473788 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082F00LogArgument.num = (55742147775802208710115428562504483183641 : Int) ∧ q11EdgeS004G008082F00LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (2692526333787704004753588620826261681961) (-20543639807082277333634395960079843473788) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 55742147775802208710115428562504483183641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55742147775802208710115428562504483183641 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55742147775802208710115428562504483183641 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58446196369347020469135009272928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55742147775802208710115428562504483183641 : Int) * 1 * (58446196369347020469135009272928200000000 : Int) = (55742147775802208710115428562504483183641 : Int) * 7305774546168377558641876159116025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082F00LogArgument / pow2z (3 : Int)) = N3.frac (55742147775802208710115428562504483183641) (58446196369347020469135009272928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (58446196369347020469135009272928200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58446196369347020469135009272928199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55742147775802208710115428562504483183641 : Int) * 3 ≤ (4 : Int) * 58446196369347020469135009272928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66558342149981455746193751404199350449077 rfl
  have hBridge42 : (q11EdgeS004G008082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (58446196369347020469135009272928200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58446196369347020469135009272928199999999 rfl
  have hInt45 : (2 : Int) * 58446196369347020469135009272928200000000 ≤ (55742147775802208710115428562504483183641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50334050588712585192076267141657049550923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G008082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55742147775802208710115428562504483183641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G008082F00LogDown_exact : rdn (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK) = q11EdgeS004G008082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogArgument = N3.frac (55742147775802208710115428562504483183641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58446196369347020469135009272928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55742147775802208710115428562504483183641 : Int) * 1 * (58446196369347020469135009272928200000000 : Int) = (55742147775802208710115428562504483183641 : Int) * 7305774546168377558641876159116025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK) = N3.frac (55742147775802208710115428562504483183641) (58446196369347020469135009272928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58446196369347020469135009272928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048642057891 : Int) * 58446196369347020469135009272928200000000 ≤ (55742147775802208710115428562504483183641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49072146412063802934352741056308444412416 rfl
  have hInt18 : (55742147775802208710115428562504483183641 : Int) * 1099511627776 < ((1048642057891 : Int)+1) * 58446196369347020469135009272928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9374049957283217534782268216619755587583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK)) = N3.frac (1048642057891) 1099511627776 := root129_rdn_cert (1048642057891 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F00LogDown = N3.frac (1048642057891) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048642057891 : Int) * 1099511627776 = (1048642057891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK)) = q11EdgeS004G008082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F00LogUp_exact : rup (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK) = q11EdgeS004G008082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogArgument = N3.frac (55742147775802208710115428562504483183641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58446196369347020469135009272928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55742147775802208710115428562504483183641 : Int) * 1 * (58446196369347020469135009272928200000000 : Int) = (55742147775802208710115428562504483183641 : Int) * 7305774546168377558641876159116025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK) = N3.frac (55742147775802208710115428562504483183641) (58446196369347020469135009272928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58446196369347020469135009272928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048642057892 : Int)-1) * 58446196369347020469135009272928200000000 < (55742147775802208710115428562504483183641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49072146412063802934352741056308444412415 rfl
  have hInt18 : (55742147775802208710115428562504483183641 : Int) * 1099511627776 ≤ (1048642057892 : Int) * 58446196369347020469135009272928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9374049957283217534782268216619755587584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK)) = N3.frac (1048642057892) 1099511627776 := root129_rup_cert (1048642057892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F00LogUp = N3.frac (262160514473) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048642057892 : Int) * 274877906944 = (262160514473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082F00LogArgument / pow2z q11EdgeS004G008082F00LogK)) = q11EdgeS004G008082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F00LogY_exact : logCoordinate q11EdgeS004G008082F00LogDown = q11EdgeS004G008082F00LogY := by
  have hBridge1 : q11EdgeS004G008082F00LogDown = N3.frac (1048642057891) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048642057891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50869569885 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082F00LogDown - (1 : Rat)) = N3.frac (-50869569885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048642057891 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148153685667 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082F00LogDown + (1 : Rat)) = N3.frac (2148153685667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50869569885 : Int) * 1099511627776 * (2148153685667 : Int) = (-50869569885 : Int) * 1099511627776 * (2148153685667 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082F00LogDown - (1 : Rat)) / (q11EdgeS004G008082F00LogDown + (1 : Rat))) = N3.frac (-50869569885) (2148153685667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082F00LogDown = ((q11EdgeS004G008082F00LogDown - (1 : Rat)) / (q11EdgeS004G008082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082F00LogDown = N3.frac (-50869569885) (2148153685667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt23 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50869569885 : Int) * 2148153685667 = (-50869569885 : Int) * 2148153685667 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082F00LogDown = q11EdgeS004G008082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082F00LogH0 : Rat := ((161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348 : Rat) / 161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573)
def q11EdgeS004G008082F00LogH1 : Rat := ((34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437 : Rat) / 104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471)
def q11EdgeS004G008082F00LogH2 : Rat := ((7569319144255085890570009621959615872741832126852003268058485025693926952288 : Rat) / 37831435704354279045770140354231440502855409611727425774966898164939530887065)
def q11EdgeS004G008082F00LogH3 : Rat := ((234338446331517841467399203903565045734043396352231 : Rat) / 1639653652886516936043737106379179035823614654858717)
def q11EdgeS004G008082F00LogH4 : Rat := ((50783496247954442743802804 : Rat) / 456841861467226907882254011)
def q11EdgeS004G008082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F00LogP1 : Rat := ((2587713140284898913225 : Rat) / 4614564257244716241234889)
def q11EdgeS004G008082F00LogP2 : Rat := ((6696259296403132922729271943756786079900625 : Rat) / 21294203284240479688879702680249078387319670842321)
def q11EdgeS004G008082F00LogP3 : Rat := ((17327998172057298797531197392663563780799728884594996078498265625 : Rat) / 98263469361959166352649715205795949358065998991499807207706228999842937369)
def q11EdgeS004G008082F00LogP4 : Rat := ((44839888564665380778861590042774981045006341052309329811174189252060105166609875390625 : Rat) / 453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041)
def q11EdgeS004G008082F00LogP5 : Rat := ((116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625 : Rat) / 2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449)
def q11EdgeS004G008082F00LogP6 : Rat := ((300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625 : Rat) / 9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161)
theorem q11EdgeS004G008082F00LogH6_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 6 0 = q11EdgeS004G008082F00LogH6 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082F00LogH5_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 5 1 = q11EdgeS004G008082F00LogH5 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587713140284898913225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614564257244716241234889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH6)) = q11EdgeS004G008082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 5 0 q11EdgeS004G008082F00LogH6 q11EdgeS004G008082F00LogH5 q11EdgeS004G008082F00LogH6_exact hBridge32
theorem q11EdgeS004G008082F00LogH4_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 4 2 = q11EdgeS004G008082F00LogH4 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH4 = N3.frac (50783496247954442743802804) (456841861467226907882254011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50760206829691878653583779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587713140284898913225 : Int) * (1 : Int) * (50760206829691878653583779 : Int) = (2587713140284898913225 : Int) * 4614564257244716241234889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH5) = N3.frac (2587713140284898913225) (50760206829691878653583779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50760206829691878653583779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456841861467226907882254011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50760206829691878653583779 + (2587713140284898913225 : Int) * 9) * (456841861467226907882254011 : Int) = (50783496247954442743802804 : Int) * 9 * 50760206829691878653583779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH5)) = N3.frac (50783496247954442743802804) (456841861467226907882254011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456841861467226907882254011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456841861467226907882254011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50783496247954442743802804 : Int) * 456841861467226907882254011 = (50783496247954442743802804 : Int) * 456841861467226907882254011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH5)) = q11EdgeS004G008082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 4 1 q11EdgeS004G008082F00LogH5 q11EdgeS004G008082F00LogH4 q11EdgeS004G008082F00LogH5_exact hBridge32
theorem q11EdgeS004G008082F00LogH3_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 3 3 = q11EdgeS004G008082F00LogH3 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH3 = N3.frac (234338446331517841467399203903565045734043396352231) (1639653652886516936043737106379179035823614654858717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F00LogH4 = N3.frac (50783496247954442743802804) (456841861467226907882254011) := rfl
  have hInt19 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456841861467226907882254011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234236236126645276577676729482739862260516379265531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587713140284898913225 : Int) * (50783496247954442743802804 : Int) * (234236236126645276577676729482739862260516379265531 : Int) = (14601457838937841388924917260740496218145298100 : Int) * 4614564257244716241234889 * 456841861467226907882254011 := rfl
  have hBridge23 : ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH4) = N3.frac (14601457838937841388924917260740496218145298100) (234236236126645276577676729482739862260516379265531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234236236126645276577676729482739862260516379265531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1639653652886516936043737106379179035823614654858717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234236236126645276577676729482739862260516379265531 + (14601457838937841388924917260740496218145298100 : Int) * 7) * (1639653652886516936043737106379179035823614654858717 : Int) = (234338446331517841467399203903565045734043396352231 : Int) * 7 * 234236236126645276577676729482739862260516379265531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH4)) = N3.frac (234338446331517841467399203903565045734043396352231) (1639653652886516936043737106379179035823614654858717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1639653652886516936043737106379179035823614654858717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1639653652886516936043737106379179035823614654858717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234338446331517841467399203903565045734043396352231 : Int) * 1639653652886516936043737106379179035823614654858717 = (234338446331517841467399203903565045734043396352231 : Int) * 1639653652886516936043737106379179035823614654858717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH4)) = q11EdgeS004G008082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 3 2 q11EdgeS004G008082F00LogH4 q11EdgeS004G008082F00LogH3 q11EdgeS004G008082F00LogH4_exact hBridge32
theorem q11EdgeS004G008082F00LogH2_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 2 4 = q11EdgeS004G008082F00LogH2 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH2 = N3.frac (7569319144255085890570009621959615872741832126852003268058485025693926952288) (37831435704354279045770140354231440502855409611727425774966898164939530887065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F00LogH3 = N3.frac (234338446331517841467399203903565045734043396352231) (1639653652886516936043737106379179035823614654858717) := rfl
  have hInt19 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1639653652886516936043737106379179035823614654858717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7566287140870855809154028070846288100571081922345485154993379632987906177413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587713140284898913225 : Int) * (234338446331517841467399203903565045734043396352231 : Int) * (7566287140870855809154028070846288100571081922345485154993379632987906177413 : Int) = (606400676846016283196310222665554434150040901303622613021078541204154975 : Int) * 4614564257244716241234889 * 1639653652886516936043737106379179035823614654858717 := rfl
  have hBridge23 : ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH3) = N3.frac (606400676846016283196310222665554434150040901303622613021078541204154975) (7566287140870855809154028070846288100571081922345485154993379632987906177413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7566287140870855809154028070846288100571081922345485154993379632987906177413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37831435704354279045770140354231440502855409611727425774966898164939530887065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7566287140870855809154028070846288100571081922345485154993379632987906177413 + (606400676846016283196310222665554434150040901303622613021078541204154975 : Int) * 5) * (37831435704354279045770140354231440502855409611727425774966898164939530887065 : Int) = (7569319144255085890570009621959615872741832126852003268058485025693926952288 : Int) * 5 * 7566287140870855809154028070846288100571081922345485154993379632987906177413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH3)) = N3.frac (7569319144255085890570009621959615872741832126852003268058485025693926952288) (37831435704354279045770140354231440502855409611727425774966898164939530887065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37831435704354279045770140354231440502855409611727425774966898164939530887065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37831435704354279045770140354231440502855409611727425774966898164939530887065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7569319144255085890570009621959615872741832126852003268058485025693926952288 : Int) * 37831435704354279045770140354231440502855409611727425774966898164939530887065 = (7569319144255085890570009621959615872741832126852003268058485025693926952288 : Int) * 37831435704354279045770140354231440502855409611727425774966898164939530887065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH3)) = q11EdgeS004G008082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 2 3 q11EdgeS004G008082F00LogH3 q11EdgeS004G008082F00LogH2 q11EdgeS004G008082F00LogH3_exact hBridge32
theorem q11EdgeS004G008082F00LogH1_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 1 5 = q11EdgeS004G008082F00LogH1 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH1 = N3.frac (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437) (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F00LogH2 = N3.frac (7569319144255085890570009621959615872741832126852003268058485025693926952288) (37831435704354279045770140354231440502855409611727425774966898164939530887065) := rfl
  have hInt19 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37831435704354279045770140354231440502855409611727425774966898164939530887065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34915118200312968419140782263603146399682101738982124288551036618126860865801530473951084758639362157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587713140284898913225 : Int) * (7569319144255085890570009621959615872741832126852003268058485025693926952288 : Int) * (34915118200312968419140782263603146399682101738982124288551036618126860865801530473951084758639362157 : Int) = (3917445322519786413781615392214751512064138895862336713202682012193084626439189330901877525441760 : Int) * 4614564257244716241234889 * 37831435704354279045770140354231440502855409611727425774966898164939530887065 := rfl
  have hBridge23 : ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH2) = N3.frac (3917445322519786413781615392214751512064138895862336713202682012193084626439189330901877525441760) (34915118200312968419140782263603146399682101738982124288551036618126860865801530473951084758639362157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34915118200312968419140782263603146399682101738982124288551036618126860865801530473951084758639362157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34915118200312968419140782263603146399682101738982124288551036618126860865801530473951084758639362157 + (3917445322519786413781615392214751512064138895862336713202682012193084626439189330901877525441760 : Int) * 3) * (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 : Int) = (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437 : Int) * 3 * 34915118200312968419140782263603146399682101738982124288551036618126860865801530473951084758639362157 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH2)) = N3.frac (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437) (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437 : Int) * 104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 = (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437 : Int) * 104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH2)) = q11EdgeS004G008082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 1 4 q11EdgeS004G008082F00LogH2 q11EdgeS004G008082F00LogH1 q11EdgeS004G008082F00LogH2_exact hBridge32
theorem q11EdgeS004G008082F00LogH0_exact : hsum (q11EdgeS004G008082F00LogY ^ 2) 0 6 = q11EdgeS004G008082F00LogH0 := by
  have hBridge1 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt2 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge6 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge8 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F00LogH0 = N3.frac (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348) (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F00LogH1 = N3.frac (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437) (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471) := rfl
  have hInt19 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587713140284898913225 : Int) * (34926870536280527778382127109779790654218294155669711298690644664163440119680848041943790391215687437 : Int) * (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) = (30126907278587531972130344520305959481569982947155507064830638571191029711865370759451885025916910017950789705790861884775 : Int) * 4614564257244716241234889 * 104745354600938905257422346790809439199046305216946372865653109854380582597404591421853254275918086471 := rfl
  have hBridge23 : ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH1) = N3.frac (30126907278587531972130344520305959481569982947155507064830638571191029711865370759451885025916910017950789705790861884775) (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 + (30126907278587531972130344520305959481569982947155507064830638571191029711865370759451885025916910017950789705790861884775 : Int) * 1) * (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) = (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348 : Int) * 1 * 161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH1)) = N3.frac (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348) (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348 : Int) * 161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 = (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348 : Int) * 161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F00LogY ^ 2) * q11EdgeS004G008082F00LogH1)) = q11EdgeS004G008082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 0 5 q11EdgeS004G008082F00LogH1 q11EdgeS004G008082F00LogH0 q11EdgeS004G008082F00LogH1_exact hBridge32
theorem q11EdgeS004G008082F00LogP0_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F00LogP0 := by
  have hBridge1 : q11EdgeS004G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082F00LogP1_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F00LogP1 := by
  have hBridge1 : q11EdgeS004G008082F00LogP1 = N3.frac (2587713140284898913225) (4614564257244716241234889) := rfl
  have hBridge2 : q11EdgeS004G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt4 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge8 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge10 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2587713140284898913225 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 1 * 4614564257244716241234889 := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogP0 * (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2587713140284898913225 : Int) * 4614564257244716241234889 = (2587713140284898913225 : Int) * 4614564257244716241234889 := rfl
  have hBridge19 : (q11EdgeS004G008082F00LogP0 * (q11EdgeS004G008082F00LogY ^ 2)) = q11EdgeS004G008082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 0 q11EdgeS004G008082F00LogP0 q11EdgeS004G008082F00LogP1 q11EdgeS004G008082F00LogP0_exact hBridge19
theorem q11EdgeS004G008082F00LogP2_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F00LogP2 := by
  have hBridge1 : q11EdgeS004G008082F00LogP2 = N3.frac (6696259296403132922729271943756786079900625) (21294203284240479688879702680249078387319670842321) := rfl
  have hBridge2 : q11EdgeS004G008082F00LogP1 = N3.frac (2587713140284898913225) (4614564257244716241234889) := rfl
  have hBridge3 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt4 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge8 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge10 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge9.trans hBridge8
  have hInt11 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21294203284240479688879702680249078387319670842321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2587713140284898913225 : Int) * (2587713140284898913225 : Int) * (21294203284240479688879702680249078387319670842321 : Int) = (6696259296403132922729271943756786079900625 : Int) * 4614564257244716241234889 * 4614564257244716241234889 := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogP1 * (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (6696259296403132922729271943756786079900625) (21294203284240479688879702680249078387319670842321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21294203284240479688879702680249078387319670842321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21294203284240479688879702680249078387319670842321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6696259296403132922729271943756786079900625 : Int) * 21294203284240479688879702680249078387319670842321 = (6696259296403132922729271943756786079900625 : Int) * 21294203284240479688879702680249078387319670842321 := rfl
  have hBridge19 : (q11EdgeS004G008082F00LogP1 * (q11EdgeS004G008082F00LogY ^ 2)) = q11EdgeS004G008082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 1 q11EdgeS004G008082F00LogP1 q11EdgeS004G008082F00LogP2 q11EdgeS004G008082F00LogP1_exact hBridge19
theorem q11EdgeS004G008082F00LogP3_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F00LogP3 := by
  have hBridge1 : q11EdgeS004G008082F00LogP3 = N3.frac (17327998172057298797531197392663563780799728884594996078498265625) (98263469361959166352649715205795949358065998991499807207706228999842937369) := rfl
  have hBridge2 : q11EdgeS004G008082F00LogP2 = N3.frac (6696259296403132922729271943756786079900625) (21294203284240479688879702680249078387319670842321) := rfl
  have hBridge3 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt4 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge8 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge10 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge9.trans hBridge8
  have hInt11 : (21294203284240479688879702680249078387319670842321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98263469361959166352649715205795949358065998991499807207706228999842937369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6696259296403132922729271943756786079900625 : Int) * (2587713140284898913225 : Int) * (98263469361959166352649715205795949358065998991499807207706228999842937369 : Int) = (17327998172057298797531197392663563780799728884594996078498265625 : Int) * 21294203284240479688879702680249078387319670842321 * 4614564257244716241234889 := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogP2 * (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (17327998172057298797531197392663563780799728884594996078498265625) (98263469361959166352649715205795949358065998991499807207706228999842937369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98263469361959166352649715205795949358065998991499807207706228999842937369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98263469361959166352649715205795949358065998991499807207706228999842937369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17327998172057298797531197392663563780799728884594996078498265625 : Int) * 98263469361959166352649715205795949358065998991499807207706228999842937369 = (17327998172057298797531197392663563780799728884594996078498265625 : Int) * 98263469361959166352649715205795949358065998991499807207706228999842937369 := rfl
  have hBridge19 : (q11EdgeS004G008082F00LogP2 * (q11EdgeS004G008082F00LogY ^ 2)) = q11EdgeS004G008082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 2 q11EdgeS004G008082F00LogP2 q11EdgeS004G008082F00LogP3 q11EdgeS004G008082F00LogP2_exact hBridge19
theorem q11EdgeS004G008082F00LogP4_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F00LogP4 := by
  have hBridge1 : q11EdgeS004G008082F00LogP4 = N3.frac (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625) (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041) := rfl
  have hBridge2 : q11EdgeS004G008082F00LogP3 = N3.frac (17327998172057298797531197392663563780799728884594996078498265625) (98263469361959166352649715205795949358065998991499807207706228999842937369) := rfl
  have hBridge3 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt4 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge8 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge10 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge9.trans hBridge8
  have hInt11 : (98263469361959166352649715205795949358065998991499807207706228999842937369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17327998172057298797531197392663563780799728884594996078498265625 : Int) * (2587713140284898913225 : Int) * (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 : Int) = (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625 : Int) * 98263469361959166352649715205795949358065998991499807207706228999842937369 * 4614564257244716241234889 := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogP3 * (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625) (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625 : Int) * 453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 = (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625 : Int) * 453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 := rfl
  have hBridge19 : (q11EdgeS004G008082F00LogP3 * (q11EdgeS004G008082F00LogY ^ 2)) = q11EdgeS004G008082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 3 q11EdgeS004G008082F00LogP3 q11EdgeS004G008082F00LogP4 q11EdgeS004G008082F00LogP3_exact hBridge19
theorem q11EdgeS004G008082F00LogP5_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F00LogP5 := by
  have hBridge1 : q11EdgeS004G008082F00LogP5 = N3.frac (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625) (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449) := rfl
  have hBridge2 : q11EdgeS004G008082F00LogP4 = N3.frac (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625) (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041) := rfl
  have hBridge3 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt4 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge8 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge10 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge9.trans hBridge8
  have hInt11 : (453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44839888564665380778861590042774981045006341052309329811174189252060105166609875390625 : Int) * (2587713140284898913225 : Int) * (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 : Int) = (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625 : Int) * 453443093510558031417412756670170732463403918688079536214948527508141050205214681479884217644667041 * 4614564257244716241234889 := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogP4 * (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625) (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625 : Int) * 2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 = (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625 : Int) * 2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 := rfl
  have hBridge19 : (q11EdgeS004G008082F00LogP4 * (q11EdgeS004G008082F00LogY ^ 2)) = q11EdgeS004G008082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 4 q11EdgeS004G008082F00LogP4 q11EdgeS004G008082F00LogP5 q11EdgeS004G008082F00LogP4_exact hBridge19
theorem q11EdgeS004G008082F00LogP6_exact : (q11EdgeS004G008082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F00LogP6 := by
  have hBridge1 : q11EdgeS004G008082F00LogP6 = N3.frac (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625) (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161) := rfl
  have hBridge2 : q11EdgeS004G008082F00LogP5 = N3.frac (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625) (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449) := rfl
  have hBridge3 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hInt4 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge8 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge10 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge9.trans hBridge8
  have hInt11 : (2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116032768847695181065766842914660451569295913487324561476005799296134327188500663356429306368841734853515625 : Int) * (2587713140284898913225 : Int) * (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 : Int) = (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625 : Int) * 2092442292008294633360900004398438817312509807209906770014251502802118852633696603550585733832911508239910852968451077593449 * 4614564257244716241234889 := rfl
  have hBridge15 : (q11EdgeS004G008082F00LogP5 * (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625) (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625 : Int) * 9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 = (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625 : Int) * 9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 := rfl
  have hBridge19 : (q11EdgeS004G008082F00LogP5 * (q11EdgeS004G008082F00LogY ^ 2)) = q11EdgeS004G008082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00LogY ^ 2) 5 q11EdgeS004G008082F00LogP5 q11EdgeS004G008082F00LogP6 q11EdgeS004G008082F00LogP5_exact hBridge19
def q11EdgeS004G008082F00LogPositive : QI := ⟨((1117143112661 : Rat) / 549755813888), ((558571556331 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082F00LogPositive_exact : logPos q11EdgeS004G008082F00LogArgument q11EdgeS004G008082F00LogK = q11EdgeS004G008082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082F00LogArgument q11EdgeS004G008082F00LogK q11EdgeS004G008082F00LogDown q11EdgeS004G008082F00LogUp q11EdgeS004G008082F00LogY q11EdgeS004G008082F00LogH0 q11EdgeS004G008082F00LogP6 q11EdgeS004G008082F00LogPositive
    q11EdgeS004G008082F00LogDown_exact q11EdgeS004G008082F00LogUp_exact q11EdgeS004G008082F00LogY_exact q11EdgeS004G008082F00LogH0_exact q11EdgeS004G008082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F00LogDown = N3.frac (1048642057891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082F00LogUp = N3.frac (262160514473) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G008082F00LogY = N3.frac (-50869569885) (2148153685667) := rfl
  have hBridge7 : q11EdgeS004G008082F00LogH0 = N3.frac (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348) (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573) := rfl
  have hBridge8 : q11EdgeS004G008082F00LogP6 = N3.frac (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625) (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048642057891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048642057890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148153685667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148153685666 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50869569885 : Int) * 1 < (0 : Int) * 2148153685667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50869569884 rfl
  have hBridge16 : q11EdgeS004G008082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082F00LogY) = N3.frac (50869569885) (2148153685667) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50869569885) (2148153685667))
  have hInt18 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50869569885 : Int) * (161148183391917274300761430683200094892544825138109976798162196354334342682506503844154553390160103044491086468276523836580348 : Int) * (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) = (-8197538776895932129181298106851630522574940547858190241549840387011903067743302964267241202421713033160540587357570464809792332003619980 : Int) * 2148153685667 * 161118056484638686768789300338679788933063255155162821291097365715763151652794638473395101505134186134473135678570732974695573 := rfl
  have hBridge22 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0) = N3.frac (-8197538776895932129181298106851630522574940547858190241549840387011903067743302964267241202421713033160540587357570464809792332003619980) (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8197538776895932129181298106851630522574940547858190241549840387011903067743302964267241202421713033160540587357570464809792332003619980 : Int) * (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) = (-16395077553791864258362596213703261045149881095716380483099680774023806135486605928534482404843426066321081174715140929619584664007239960 : Int) * 1 * 346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) = N3.frac (-16395077553791864258362596213703261045149881095716380483099680774023806135486605928534482404843426066321081174715140929619584664007239960) (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20741947759073776536166187085735873999727506729390053466932392240988545134553386299512194762237975862812671855539250351319032671775770510893125831353806293606387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50869569885 : Int) * (300259520650821088501760056218289319961826709951433142707170388932173303804008563225769028279175734061861939269602706133056640625 : Int) * (20741947759073776536166187085735873999727506729390053466932392240988545134553386299512194762237975862812671855539250351319032671775770510893125831353806293606387 : Int) = (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * 2148153685667 * 9655709411048687775333314822672267516560438410087144694865845564263259936725519674220270296691112011811063761790986952688370792396367670670056642161 := rfl
  have hBridge32 : ((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) = N3.frac (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125) (20741947759073776536166187085735873999727506729390053466932392240988545134553386299512194762237975862812671855539250351319032671775770510893125831353806293606387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148153685667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50869569885 : Int) * (-50869569885 : Int) * (4614564257244716241234889 : Int) = (2587713140284898913225 : Int) * 2148153685667 * 2148153685667 := rfl
  have hBridge37 : (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) = N3.frac (2587713140284898913225) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082F00LogY ^ 2) = (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogY) := pow_two q11EdgeS004G008082F00LogY
  have hBridge39 : (q11EdgeS004G008082F00LogY ^ 2) = N3.frac (2587713140284898913225) (4614564257244716241234889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614564257244716241234889 - (2587713140284898913225 : Int) * 1) * (4614564257244716241234889 : Int) = (4611976544104431342321664 : Int) * 1 * 4614564257244716241234889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2)) = N3.frac (4611976544104431342321664) (4614564257244716241234889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20741947759073776536166187085735873999727506729390053466932392240988545134553386299512194762237975862812671855539250351319032671775770510893125831353806293606387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614564257244716241234889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20730316279311198443597371659079032773145898519848088095073740465580192718837581299179718475607838263067955921963147506235327643373081477917386914226255494643712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611976544104431342321664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * 4614564257244716241234889 * (20730316279311198443597371659079032773145898519848088095073740465580192718837581299179718475607838263067955921963147506235327643373081477917386914226255494643712 : Int) = (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * 20741947759073776536166187085735873999727506729390053466932392240988545134553386299512194762237975862812671855539250351319032671775770510893125831353806293606387 * (4611976544104431342321664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))) = N3.frac (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125) (20730316279311198443597371659079032773145898519848088095073740465580192718837581299179718475607838263067955921963147506235327643373081477917386914226255494643712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20730316279311198443597371659079032773145898519848088095073740465580192718837581299179718475607838263067955921963147506235327643373081477917386914226255494643712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * (10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 : Int) = (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * 1 * 20730316279311198443597371659079032773145898519848088095073740465580192718837581299179718475607838263067955921963147506235327643373081477917386914226255494643712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2)))) = N3.frac (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125) (10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G008082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G008082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262160514473 : Int) * 1099511627776 - (1048642057891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082F00LogUp - q11EdgeS004G008082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048642057891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048642057891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048642057891 : Int) = (1 : Int) * 1099511627776 * (1048642057891 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082F00LogUp - q11EdgeS004G008082F00LogDown) / q11EdgeS004G008082F00LogDown) = N3.frac (1) (1048642057891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16395077553791864258362596213703261045149881095716380483099680774023806135486605928534482404843426066321081174715140929619584664007239960 : Int) * 10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 - (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * 346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191) * (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) = (-37806856558430568088181362287536631984672884624167398447739089521113712191674360378532195572627664301501839184883259070254027785836236219932963246499156680762345 : Int) * 346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 * 10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) = N3.frac (-37806856558430568088181362287536631984672884624167398447739089521113712191674360378532195572627664301501839184883259070254027785836236219932963246499156680762345) (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37806856558430568088181362287536631984672884624167398447739089521113712191674360378532195572627664301501839184883259070254027785836236219932963246499156680762345 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912) * (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 : Int) = (773349359469884091693095851548240204310646123842278133546335279716954924347978126433178218485143238744288696901276463867912627546337886448781881957787390252383133879552736560131 : Int) * 798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogK : Rat) * L2.lo)) = N3.frac (773349359469884091693095851548240204310646123842278133546335279716954924347978126433178218485143238744288696901276463867912627546337886448781881957787390252383133879552736560131) (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16395077553791864258362596213703261045149881095716380483099680774023806135486605928534482404843426066321081174715140929619584664007239960 : Int) * 10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 + (15274072669383544044172053125297797376947269354134053208847582190387820402789349950151698616916071294056060832896680715820642888936767578125 : Int) * 346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191) * (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) = (-37806856558430568085829155096451566201870388442871537651689210040577067997511832721212471230598104409178477597878184090969394417570147389696584241602894473731095 : Int) * 346106346864980484551189482585889199957481469118011452519960865657271219742578665337280485620957581068168874093120277070349985787258452191 * 10365158139655599221798685829539516386572949259924044047536870232790096359418790649589859237803919131533977960981573753117663821686540738958693457113127747321856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) = N3.frac (-37806856558430568085829155096451566201870388442871537651689210040577067997511832721212471230598104409178477597878184090969394417570147389696584241602894473731095) (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048642057891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37806856558430568085829155096451566201870388442871537651689210040577067997511832721212471230598104409178477597878184090969394417570147389696584241602894473731095 : Int) * 1048642057891 + (1 : Int) * 798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912) * (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) = (-37806856557669472180178915962332863064280343962924280051490608746176203380450544051313511918556658779574119933677964411821826674281002107018650230385013106416663 : Int) * 798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 * 1048642057891 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogUp - q11EdgeS004G008082F00LogDown) / q11EdgeS004G008082F00LogDown)) = N3.frac (-37806856557669472180178915962332863064280343962924280051490608746176203380450544051313511918556658779574119933677964411821826674281002107018650230385013106416663) (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37806856557669472180178915962332863064280343962924280051490608746176203380450544051313511918556658779574119933677964411821826674281002107018650230385013106416663 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912) * (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 : Int) = (773349359470247010504129480896739603658250893114065179350142935077167232748229912355702287276101999083063843736192578664463640548991951413974912009459245456510035596067863985149 : Int) * 798117176753481140078498808874542761766117093014151391660339007924837419675246880018419161310901773128116302995581178990060114269863636899819396197710836543782912 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogUp - q11EdgeS004G008082F00LogDown) / q11EdgeS004G008082F00LogDown)) + ((q11EdgeS004G008082F00LogK : Rat) * L2.hi)) = N3.frac (773349359470247010504129480896739603658250893114065179350142935077167232748229912355702287276101999083063843736192578664463640548991951413974912009459245456510035596067863985149) (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2234286225322 : Int) * 380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 ≤ (773349359469884091693095851548240204310646123842278133546335279716954924347978126433178218485143238744288696901276463867912627546337886448781881957787390252383133879552736560131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158975974713308783847934126610248037263283894963907716198410710766343439021776215158405723671891914686275865794891447630825539720665057511419613221082880683163298064942713798656 rfl
  have hInt115 : (773349359469884091693095851548240204310646123842278133546335279716954924347978126433178218485143238744288696901276463867912627546337886448781881957787390252383133879552736560131 : Int) * 1099511627776 < ((2234286225322 : Int)+1) * 380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221595951762922381121747998898319182359383938847924421701149744520081874772954390929478779364083433370572804685636992363061462399287924866500249620385375572836701935057286201343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogK : Rat) * L2.lo))) = N3.frac (2234286225322) 1099511627776 := root129_rdn_cert (2234286225322 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2234286225324 : Int)-1) * 380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 < (773349359470247010504129480896739603658250893114065179350142935077167232748229912355702287276101999083063843736192578664463640548991951413974912009459245456510035596067863985149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177437500907193972923872960744873126364096945326901062215897089591277793152566307956188072409647473141458927683846384806850915703353329296906656074961083624279555274543279898623 rfl
  have hInt119 : (773349359470247010504129480896739603658250893114065179350142935077167232748229912355702287276101999083063843736192578664463640548991951413974912009459245456510035596067863985149 : Int) * 1099511627776 ≤ (2234286225324 : Int) * 380571926476231164969682125508567219622667833811832137899560455286425313794730606087884503035975348056848670480528439993887002119952982377919862841468256256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203134425569037192045809164763694093258570888484931075683663365695147520642164298131696430626327874915389742796682055187036086416599653081013206766507172631720444725456720101376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogUp - q11EdgeS004G008082F00LogDown) / q11EdgeS004G008082F00LogDown)) + ((q11EdgeS004G008082F00LogK : Rat) * L2.hi))) = N3.frac (2234286225324) 1099511627776 := root129_rup_cert (2234286225324 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082F00LogPositive.lo = N3.frac (1117143112661) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G008082F00LogPositive.hi = N3.frac (558571556331) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2234286225322 : Int) * 549755813888 = (1117143112661 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogK : Rat) * L2.lo))) = q11EdgeS004G008082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2234286225324 : Int) * 274877906944 = (558571556331 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082F00LogY * q11EdgeS004G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F00LogY) * q11EdgeS004G008082F00LogP6) / ((1 : Rat) - (q11EdgeS004G008082F00LogY ^ 2))))) + ((q11EdgeS004G008082F00LogUp - q11EdgeS004G008082F00LogDown) / q11EdgeS004G008082F00LogDown)) + ((q11EdgeS004G008082F00LogK : Rat) * L2.hi))) = q11EdgeS004G008082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082F00LogValue : QI := ⟨((1117143112661 : Rat) / 549755813888), ((558571556331 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082F00LogValue_exact : logI q11EdgeS004G008082F00LogArgument = q11EdgeS004G008082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082F00LogArgument q11EdgeS004G008082F00LogK q11EdgeS004G008082F00LogPositive q11EdgeS004G008082F00LogValue q11EdgeS004G008082F00LogK_exact q11EdgeS004G008082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F00LogArgument = N3.frac (55742147775802208710115428562504483183641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (55742147775802208710115428562504483183641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55742147775802208710115428562504483183640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F00LogPositive.lo = N3.frac (1117143112661) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G008082F00LogPositive.hi = N3.frac (558571556331) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G008082F00LogValue.lo = N3.frac (1117143112661) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G008082F00LogValue.hi = N3.frac (558571556331) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1117143112661 : Int) * 549755813888 = (1117143112661 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G008082F00LogPositive.lo = q11EdgeS004G008082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (558571556331 : Int) * 274877906944 = (558571556331 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G008082F00LogPositive.hi = q11EdgeS004G008082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082F00AtanMagnitude : Rat := ((229633118547181786629 : Rat) / 54870562618750000000)
def q11EdgeS004G008082F00AtanReduced : Rat := ((54870562618750000000 : Rat) / 229633118547181786629)
def q11EdgeS004G008082F00AtanRatio : Rat := ((-10150868072181786629 : Rat) / 973403036807477146516)
def q11EdgeS004G008082F00AtanDown : Rat := ((-11465957117 : Rat) / 1099511627776)
def q11EdgeS004G008082F00AtanUp : Rat := ((-2866489279 : Rat) / 274877906944)
def q11EdgeS004G008082F00AtanIndex : Nat := 1
theorem q11EdgeS004G008082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082F00AtanArgument = q11EdgeS004G008082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082F00AtanArgument = N3.frac (229633118547181786629) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (229633118547181786629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229633118547181786629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082F00AtanMagnitude = N3.frac (229633118547181786629) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229633118547181786629 : Int) * 54870562618750000000 = (229633118547181786629 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082F00AtanArgument = q11EdgeS004G008082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082F00AtanMagnitude = q11EdgeS004G008082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G008082F00AtanMagnitude = N3.frac (229633118547181786629) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (229633118547181786629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174762555928431786628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (229633118547181786629 : Int) = (54870562618750000000 : Int) * 1 * (229633118547181786629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082F00AtanMagnitude) = N3.frac (54870562618750000000) (229633118547181786629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082F00AtanReduced = N3.frac (54870562618750000000) (229633118547181786629) := rfl
  have hInt14 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 229633118547181786629 = (54870562618750000000 : Int) * 229633118547181786629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082F00AtanMagnitude) = q11EdgeS004G008082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082F00AtanIndex_exact : atIdx q11EdgeS004G008082F00AtanReduced = q11EdgeS004G008082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G008082F00AtanReduced = N3.frac (54870562618750000000) (229633118547181786629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (229633118547181786629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229633118547181786628 rfl
  have hInt12 : (1 : Int) * 229633118547181786629 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209331382402818213371 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (229633118547181786629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229633118547181786628 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54870562618750000000 : Int) * 8 < (3 : Int) * 229633118547181786629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249934854691545359886 rfl
  have hBridge25 : q11EdgeS004G008082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082F00AtanIndex]
theorem q11EdgeS004G008082F00AtanRatio_exact : (q11EdgeS004G008082F00AtanReduced - (q11EdgeS004G008082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082F00AtanReduced * ((q11EdgeS004G008082F00AtanIndex : Rat) / 4)) = q11EdgeS004G008082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G008082F00AtanReduced = N3.frac (54870562618750000000) (229633118547181786629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918532474188727146516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 4 - (1 : Int) * 229633118547181786629) * (918532474188727146516 : Int) = (-10150868072181786629 : Int) * 229633118547181786629 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082F00AtanReduced - ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10150868072181786629) (918532474188727146516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (229633118547181786629 : Int) = (13717640654687500000 : Int) * 229633118547181786629 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082F00AtanReduced * ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (13717640654687500000) (229633118547181786629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 229633118547181786629 + (13717640654687500000 : Int) * 1) * (229633118547181786629 : Int) = (243350759201869286629 : Int) * 1 * 229633118547181786629 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082F00AtanReduced * ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (243350759201869286629) (229633118547181786629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (918532474188727146516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (229633118547181786629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (973403036807477146516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243350759201869286629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10150868072181786629 : Int) * 229633118547181786629 * (973403036807477146516 : Int) = (-10150868072181786629 : Int) * 918532474188727146516 * (243350759201869286629 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F00AtanReduced - ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F00AtanReduced * ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10150868072181786629) (973403036807477146516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082F00AtanRatio = N3.frac (-10150868072181786629) (973403036807477146516) := rfl
  have hInt35 : (973403036807477146516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (973403036807477146516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10150868072181786629 : Int) * 973403036807477146516 = (-10150868072181786629 : Int) * 973403036807477146516 := rfl
  have hBridge38 : ((q11EdgeS004G008082F00AtanReduced - ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F00AtanReduced * ((q11EdgeS004G008082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082F00AtanDown_exact : rdn q11EdgeS004G008082F00AtanRatio = q11EdgeS004G008082F00AtanDown := by
  have hBridge1 : q11EdgeS004G008082F00AtanRatio = N3.frac (-10150868072181786629) (973403036807477146516) := rfl
  have hInt2 : 0 < (973403036807477146516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-11465957117 : Int) * 973403036807477146516 ≤ (-10150868072181786629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208082266678280147268 rfl
  have hInt4 : (-10150868072181786629 : Int) * 1099511627776 < ((-11465957117 : Int)+1) * 973403036807477146516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765320770129196999247 rfl
  have hBridge5 : (rdn q11EdgeS004G008082F00AtanRatio) = N3.frac (-11465957117) 1099511627776 := root129_rdn_cert (-11465957117 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11465957117 : Int) * 1099511627776 = (-11465957117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082F00AtanRatio) = q11EdgeS004G008082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082F00AtanUp_exact : rup q11EdgeS004G008082F00AtanRatio = q11EdgeS004G008082F00AtanUp := by
  have hBridge1 : q11EdgeS004G008082F00AtanRatio = N3.frac (-10150868072181786629) (973403036807477146516) := rfl
  have hInt2 : 0 < (973403036807477146516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-11465957116 : Int)-1) * 973403036807477146516 < (-10150868072181786629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208082266678280147267 rfl
  have hInt4 : (-10150868072181786629 : Int) * 1099511627776 ≤ (-11465957116 : Int) * 973403036807477146516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 765320770129196999248 rfl
  have hBridge5 : (rup q11EdgeS004G008082F00AtanRatio) = N3.frac (-11465957116) 1099511627776 := root129_rup_cert (-11465957116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F00AtanUp = N3.frac (-2866489279) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11465957116 : Int) * 274877906944 = (-2866489279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082F00AtanRatio) = q11EdgeS004G008082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082F00AtanH0 : Rat := ((8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G008082F00AtanH1 : Rat := ((2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G008082F00AtanH2 : Rat := ((1224329914165237580509875083142849582269688194712682824515532593659209922813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G008082F00AtanH3 : Rat := ((144676425168982873461676730359918041204343422068719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082F00AtanH4 : Rat := ((13297000802207440975202735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F00AtanP1 : Rat := ((131468172608882951689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082F00AtanP2 : Rat := ((17283880409119041611772733873509107952721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082F00AtanP3 : Rat := ((2272280172977352651235777970543719860646192310490106339095769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082F00AtanP4 : Rat := ((298732521996729009244163248418762960346151886792776029396483589344389767971303841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082F00AtanP5 : Rat := ((39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082F00AtanP6 : Rat := ((5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082F00AtanH6_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 6 0 = q11EdgeS004G008082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082F00AtanH5_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 5 1 = q11EdgeS004G008082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-131468172608882951689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH6)) = q11EdgeS004G008082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F00AtanDown ^ 2) 5 0 q11EdgeS004G008082F00AtanH6 q11EdgeS004G008082F00AtanH5 q11EdgeS004G008082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87c3b41fdfc7b7e5 : q11EdgeS004G008082F00AtanH4 = N3.frac (13297000802207440975202735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanH4_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 4 2 = q11EdgeS004G008082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH4 = N3.frac (13297000802207440975202735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87c3b41fdfc7b7e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-131468172608882951689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-131468172608882951689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH5) = N3.frac (-131468172608882951689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-131468172608882951689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297000802207440975202735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH5)) = N3.frac (13297000802207440975202735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297000802207440975202735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297000802207440975202735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH5)) = q11EdgeS004G008082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F00AtanDown ^ 2) 4 1 q11EdgeS004G008082F00AtanH5 q11EdgeS004G008082F00AtanH4 q11EdgeS004G008082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4bf446374f40ad68 : q11EdgeS004G008082F00AtanH3 = N3.frac (144676425168982873461676730359918041204343422068719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanH3_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 3 3 = q11EdgeS004G008082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH3 = N3.frac (144676425168982873461676730359918041204343422068719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bf446374f40ad68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F00AtanH4 = N3.frac (13297000802207440975202735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87c3b41fdfc7b7e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-131468172608882951689 : Int) * (13297000802207440975202735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1748132396645062926866868427711105941985669415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH4) = N3.frac (-1748132396645062926866868427711105941985669415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1748132396645062926866868427711105941985669415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676425168982873461676730359918041204343422068719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH4)) = N3.frac (144676425168982873461676730359918041204343422068719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676425168982873461676730359918041204343422068719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676425168982873461676730359918041204343422068719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH4)) = q11EdgeS004G008082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F00AtanDown ^ 2) 3 2 q11EdgeS004G008082F00AtanH4 q11EdgeS004G008082F00AtanH3 q11EdgeS004G008082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_133057be9ad0dd79 : q11EdgeS004G008082F00AtanH2 = N3.frac (1224329914165237580509875083142849582269688194712682824515532593659209922813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanH2_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 2 4 = q11EdgeS004G008082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH2 = N3.frac (1224329914165237580509875083142849582269688194712682824515532593659209922813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_133057be9ad0dd79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F00AtanH3 = N3.frac (144676425168982873461676730359918041204343422068719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bf446374f40ad68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-131468172608882951689 : Int) * (144676425168982873461676730359918041204343422068719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19020345236551978270016974398589839751629164424222692548100767315116391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH3) = N3.frac (-19020345236551978270016974398589839751629164424222692548100767315116391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19020345236551978270016974398589839751629164424222692548100767315116391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224329914165237580509875083142849582269688194712682824515532593659209922813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH3)) = N3.frac (1224329914165237580509875083142849582269688194712682824515532593659209922813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224329914165237580509875083142849582269688194712682824515532593659209922813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224329914165237580509875083142849582269688194712682824515532593659209922813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH3)) = q11EdgeS004G008082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F00AtanDown ^ 2) 2 3 q11EdgeS004G008082F00AtanH3 q11EdgeS004G008082F00AtanH2 q11EdgeS004G008082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_280126b7b7b8e125 : q11EdgeS004G008082F00AtanH1 = N3.frac (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanH1_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 1 5 = q11EdgeS004G008082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH1 = N3.frac (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_280126b7b7b8e125
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F00AtanH2 = N3.frac (1224329914165237580509875083142849582269688194712682824515532593659209922813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_133057be9ad0dd79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-131468172608882951689 : Int) * (1224329914165237580509875083142849582269688194712682824515532593659209922813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-160960416485694302633405975625939967688652058455764864185189937169866216571591790998057297981157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH2) = N3.frac (-160960416485694302633405975625939967688652058455764864185189937169866216571591790998057297981157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-160960416485694302633405975625939967688652058455764864185189937169866216571591790998057297981157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH2)) = N3.frac (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH2)) = q11EdgeS004G008082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F00AtanDown ^ 2) 1 4 q11EdgeS004G008082F00AtanH2 q11EdgeS004G008082F00AtanH1 q11EdgeS004G008082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8538dddfe8f16241 : q11EdgeS004G008082F00AtanH0 = N3.frac (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanH0_exact : hsum (-q11EdgeS004G008082F00AtanDown ^ 2) 0 6 = q11EdgeS004G008082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge8 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (-131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F00AtanH0 = N3.frac (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8538dddfe8f16241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F00AtanH1 = N3.frac (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_280126b7b7b8e125
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-131468172608882951689 : Int) * (2466904066072165450863616664650206752398435071263478184424647867097493917060068243485523153113764123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-324319369567930641190211484416106110109906026584177133643510986388144770579767067520549542612781560298252146425550453747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH1) = N3.frac (-324319369567930641190211484416106110109906026584177133643510986388144770579767067520549542612781560298252146425550453747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-324319369567930641190211484416106110109906026584177133643510986388144770579767067520549542612781560298252146425550453747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH1)) = N3.frac (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F00AtanDown ^ 2)) * q11EdgeS004G008082F00AtanH1)) = q11EdgeS004G008082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F00AtanDown ^ 2) 0 5 q11EdgeS004G008082F00AtanH1 q11EdgeS004G008082F00AtanH0 q11EdgeS004G008082F00AtanH1_exact hBridge33
theorem q11EdgeS004G008082F00AtanP0_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43be56c2f44bd375 : q11EdgeS004G008082F00AtanP1 = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanP1_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP1 = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43be56c2f44bd375
  have hBridge2 : q11EdgeS004G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge10 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (131468172608882951689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00AtanP0 * (q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131468172608882951689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (131468172608882951689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F00AtanP0 * (q11EdgeS004G008082F00AtanDown ^ 2)) = q11EdgeS004G008082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00AtanDown ^ 2) 0 q11EdgeS004G008082F00AtanP0 q11EdgeS004G008082F00AtanP1 q11EdgeS004G008082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6f99b4da70fa49e : q11EdgeS004G008082F00AtanP2 = N3.frac (17283880409119041611772733873509107952721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanP2_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP2 = N3.frac (17283880409119041611772733873509107952721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6f99b4da70fa49e
  have hBridge2 : q11EdgeS004G008082F00AtanP1 = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43be56c2f44bd375
  have hBridge3 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge10 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131468172608882951689 : Int) * (131468172608882951689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17283880409119041611772733873509107952721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00AtanP1 * (q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (17283880409119041611772733873509107952721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17283880409119041611772733873509107952721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17283880409119041611772733873509107952721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F00AtanP1 * (q11EdgeS004G008082F00AtanDown ^ 2)) = q11EdgeS004G008082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00AtanDown ^ 2) 1 q11EdgeS004G008082F00AtanP1 q11EdgeS004G008082F00AtanP2 q11EdgeS004G008082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c4ffaf6bca280afd : q11EdgeS004G008082F00AtanP3 = N3.frac (2272280172977352651235777970543719860646192310490106339095769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanP3_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP3 = N3.frac (2272280172977352651235777970543719860646192310490106339095769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4ffaf6bca280afd
  have hBridge2 : q11EdgeS004G008082F00AtanP2 = N3.frac (17283880409119041611772733873509107952721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6f99b4da70fa49e
  have hBridge3 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge10 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17283880409119041611772733873509107952721 : Int) * (131468172608882951689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2272280172977352651235777970543719860646192310490106339095769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00AtanP2 * (q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (2272280172977352651235777970543719860646192310490106339095769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2272280172977352651235777970543719860646192310490106339095769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2272280172977352651235777970543719860646192310490106339095769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F00AtanP2 * (q11EdgeS004G008082F00AtanDown ^ 2)) = q11EdgeS004G008082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00AtanDown ^ 2) 2 q11EdgeS004G008082F00AtanP2 q11EdgeS004G008082F00AtanP3 q11EdgeS004G008082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b435ec9a683c5b1 : q11EdgeS004G008082F00AtanP4 = N3.frac (298732521996729009244163248418762960346151886792776029396483589344389767971303841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanP4_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP4 = N3.frac (298732521996729009244163248418762960346151886792776029396483589344389767971303841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b435ec9a683c5b1
  have hBridge2 : q11EdgeS004G008082F00AtanP3 = N3.frac (2272280172977352651235777970543719860646192310490106339095769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4ffaf6bca280afd
  have hBridge3 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge10 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2272280172977352651235777970543719860646192310490106339095769 : Int) * (131468172608882951689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (298732521996729009244163248418762960346151886792776029396483589344389767971303841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00AtanP3 * (q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (298732521996729009244163248418762960346151886792776029396483589344389767971303841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298732521996729009244163248418762960346151886792776029396483589344389767971303841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (298732521996729009244163248418762960346151886792776029396483589344389767971303841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F00AtanP3 * (q11EdgeS004G008082F00AtanDown ^ 2)) = q11EdgeS004G008082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00AtanDown ^ 2) 3 q11EdgeS004G008082F00AtanP3 q11EdgeS004G008082F00AtanP4 q11EdgeS004G008082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1532af24314abd73 : q11EdgeS004G008082F00AtanP5 = N3.frac (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanP5_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP5 = N3.frac (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1532af24314abd73
  have hBridge2 : q11EdgeS004G008082F00AtanP4 = N3.frac (298732521996729009244163248418762960346151886792776029396483589344389767971303841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b435ec9a683c5b1
  have hBridge3 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge10 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298732521996729009244163248418762960346151886792776029396483589344389767971303841 : Int) * (131468172608882951689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00AtanP4 * (q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F00AtanP4 * (q11EdgeS004G008082F00AtanDown ^ 2)) = q11EdgeS004G008082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00AtanDown ^ 2) 4 q11EdgeS004G008082F00AtanP4 q11EdgeS004G008082F00AtanP5 q11EdgeS004G008082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b79d92bafd1e3490 : q11EdgeS004G008082F00AtanP6 = N3.frac (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanP6_exact : (q11EdgeS004G008082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G008082F00AtanP6 = N3.frac (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b79d92bafd1e3490
  have hBridge2 : q11EdgeS004G008082F00AtanP5 = N3.frac (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1532af24314abd73
  have hBridge3 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11465957117 : Int) * (-11465957117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (131468172608882951689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F00AtanDown ^ 2) = (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanDown) := pow_two q11EdgeS004G008082F00AtanDown
  have hBridge10 : (q11EdgeS004G008082F00AtanDown ^ 2) = N3.frac (131468172608882951689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39273818765752892583568723090835342490208029016585829393276004980321962407952854707705968157943137449 : Int) * (131468172608882951689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F00AtanP5 * (q11EdgeS004G008082F00AtanDown ^ 2)) = N3.frac (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F00AtanP5 * (q11EdgeS004G008082F00AtanDown ^ 2)) = q11EdgeS004G008082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F00AtanDown ^ 2) 5 q11EdgeS004G008082F00AtanP5 q11EdgeS004G008082F00AtanP6 q11EdgeS004G008082F00AtanP5_exact hBridge19
def q11EdgeS004G008082F00AtanSeries : QI := ⟨((-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933 : Rat) / (45045 * 2 ^ 520)), ((-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G008082F00AtanShifted : QI := ⟨((3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G008082F00AtanPositive : QI := ⟨((19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G008082F00AtanValue : QI := ⟨((1469217479023 : Rat) / 1099511627776), ((1469217479025 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e177be41200f75b5 : q11EdgeS004G008082F00AtanSeries.lo = N3.frac (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1b35b5429465564 : q11EdgeS004G008082F00AtanSeries.hi = N3.frac (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanSeries_exact : atser q11EdgeS004G008082F00AtanRatio = q11EdgeS004G008082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082F00AtanRatio q11EdgeS004G008082F00AtanDown q11EdgeS004G008082F00AtanUp q11EdgeS004G008082F00AtanH0 q11EdgeS004G008082F00AtanP6 q11EdgeS004G008082F00AtanSeries
    q11EdgeS004G008082F00AtanDown_exact q11EdgeS004G008082F00AtanUp_exact q11EdgeS004G008082F00AtanH0_exact q11EdgeS004G008082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F00AtanDown = N3.frac (-11465957117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082F00AtanUp = N3.frac (-2866489279) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G008082F00AtanH0 = N3.frac (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8538dddfe8f16241
  have hBridge7 : q11EdgeS004G008082F00AtanP6 = N3.frac (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b79d92bafd1e3490
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11465957117 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11465957116 rfl
  have hBridge11 : q11EdgeS004G008082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11465957117 : Int) * (8947171508201570332516569719506020038442320666126675294824591159426955865517774972324200599573064804365106238739144514094093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-102587884831483419224694419095796744184122340235771333420242094271046786247878426833925145896010449555112302544532195147868672441009881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanH0) = N3.frac (-102587884831483419224694419095796744184122340235771333420242094271046786247878426833925145896010449555112302544532195147868672441009881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082F00AtanDown) = N3.frac (11465957117) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11465957117) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11465957117 : Int) * (5163257184505987685864597363799393647110092074652600958703605204413894291102580903110930089596760786294636908968553701361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) = N3.frac (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) / (13 : Rat)) = N3.frac (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-102587884831483419224694419095796744184122340235771333420242094271046786247878426833925145896010449555112302544532195147868672441009881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanH0) - (((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) / (13 : Rat))) = N3.frac (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-102587884831483419224694419095796744184122340235771333420242094271046786247878426833925145896010449555112302544532195147868672441009881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (59201685461587811635853540441795095748366546705888285265008625187107731060753307283093056301301426997761508125318869441316850536237 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1612274855781619595279491897107513736516242728361134163448576826310496092379352784630267225318664220903418614298626123671413731777627807012610461526534432364523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanH0) + (((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) / (13 : Rat))) = N3.frac (-1612274855781619595279491897107513736516242728361134163448576826310496092379352784630267225318664220903418614298626123671413731777627807012610461526534432364523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2866489279 : Int) * 1099511627776 - (-11465957117 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G008082F00AtanUp - q11EdgeS004G008082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1612274855781619595279491897107513736516242728361134163448576826310496092379352784630267225318664220903418614298626123671413731777627807012610461526534432364523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanH0) + (((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F00AtanUp - q11EdgeS004G008082F00AtanDown)) = N3.frac (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082F00AtanSeries.lo = N3.frac (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e177be41200f75b5
  have hBridge53 : q11EdgeS004G008082F00AtanSeries.hi = N3.frac (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1b35b5429465564
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanH0) - (((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) / (13 : Rat))) = q11EdgeS004G008082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082F00AtanDown * q11EdgeS004G008082F00AtanH0) + (((-q11EdgeS004G008082F00AtanDown) * q11EdgeS004G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F00AtanUp - q11EdgeS004G008082F00AtanDown)) = q11EdgeS004G008082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_690f24cb8a42adcb : q11EdgeS004G008082F00AtanShifted.lo = N3.frac (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49c977c4eb2d8a97 : q11EdgeS004G008082F00AtanShifted.hi = N3.frac (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanShifted_exact : atanS q11EdgeS004G008082F00AtanReduced = q11EdgeS004G008082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082F00AtanReduced q11EdgeS004G008082F00AtanRatio q11EdgeS004G008082F00AtanIndex q11EdgeS004G008082F00AtanSeries q11EdgeS004G008082F00AtanShifted
    q11EdgeS004G008082F00AtanIndex_exact q11EdgeS004G008082F00AtanRatio_exact q11EdgeS004G008082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082F00AtanSeries.lo = N3.frac (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e177be41200f75b5
  have hBridge9 : q11EdgeS004G008082F00AtanSeries.hi = N3.frac (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1b35b5429465564
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1612274855781619595279492307375193985319777364826169425088590362490664764185169671140039771975240471923838086133506291690302826264879115472375689852308648486933 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082F00AtanSeries.lo) = N3.frac (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1612274855641000431830508027044929689300209552118688560112233200820045367133027914655130882960345032490923618457731719559049970449302352948136920714912591386603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082F00AtanSeries.hi) = N3.frac (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082F00AtanShifted.lo = N3.frac (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_690f24cb8a42adcb
  have hBridge21 : q11EdgeS004G008082F00AtanShifted.hi = N3.frac (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49c977c4eb2d8a97
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082F00AtanSeries.lo) = q11EdgeS004G008082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082F00AtanSeries.hi) = q11EdgeS004G008082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_76afb458351485fb : q11EdgeS004G008082F00AtanPositive.lo = N3.frac (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ccf6d0a2d2728af : q11EdgeS004G008082F00AtanPositive.hi = N3.frac (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F00AtanPositive_exact : atanP q11EdgeS004G008082F00AtanMagnitude = q11EdgeS004G008082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082F00AtanMagnitude q11EdgeS004G008082F00AtanReduced q11EdgeS004G008082F00AtanShifted q11EdgeS004G008082F00AtanPositive
    q11EdgeS004G008082F00AtanReduced_exact q11EdgeS004G008082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F00AtanMagnitude = N3.frac (229633118547181786629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (229633118547181786629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174762555928431786628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082F00AtanShifted.lo = N3.frac (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_690f24cb8a42adcb
  have hBridge24 : q11EdgeS004G008082F00AtanShifted.hi = N3.frac (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49c977c4eb2d8a97
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3458448934331258326358633245892635777739451801454679665785118472569799077291963291204655026341982544141260647728361350804249360254274449791171696885112059811936773186541910533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F00AtanShifted.hi) = N3.frac (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3458448934317847837871560387947112743583517702810222590432615757004539659832636035669155293207613375258816726954915287518402157174840434729362068485564168832087206049360315899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F00AtanShifted.lo) = N3.frac (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082F00AtanPositive.lo = N3.frac (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76afb458351485fb
  have hBridge46 : q11EdgeS004G008082F00AtanPositive.hi = N3.frac (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ccf6d0a2d2728af
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F00AtanShifted.hi) = q11EdgeS004G008082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F00AtanShifted.lo) = q11EdgeS004G008082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082F00AtanValue_exact : atanI q11EdgeS004G008082F00AtanArgument = q11EdgeS004G008082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082F00AtanArgument q11EdgeS004G008082F00AtanMagnitude q11EdgeS004G008082F00AtanPositive q11EdgeS004G008082F00AtanValue
    q11EdgeS004G008082F00AtanMagnitude_exact q11EdgeS004G008082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F00AtanArgument = N3.frac (229633118547181786629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (229633118547181786629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229633118547181786629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F00AtanPositive.lo = N3.frac (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76afb458351485fb
  have hBridge10 : q11EdgeS004G008082F00AtanPositive.hi = N3.frac (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ccf6d0a2d2728af
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1469217479023 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13562023603875955299115474688226111715844761719760174804077853269894741630787137009312091572380602302329394413117941096809761357815545766517606788493663862472957197164899991552 rfl
  have hInt13 : (19702924044129238603614335381972762679189981012477246892102663854102818076892738361403950921357904807345416178269491743605979855205457645615932075093502884331548146545604101627 : Int) * 1099511627776 < ((1469217479023 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1182964389392215754358938301133808665315102376640810540149632697694293055117719523159598558501432973556774655534653243051257774295394986491111564032680329527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G008082F00AtanPositive.lo) = N3.frac (1469217479023) 1099511627776 := root129_rdn_cert (1469217479023 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1469217479025 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13562023717361998568910820540840021176521272757063941924033015243933545859922388137563117297751204227310392768953591165828855443428177325113364041486060275613317128443444330495 rfl
  have hInt17 : (19702924044142649092175133179884626568613287176068503569360965890150082421073203046777395827921798258890218549697347983271257903628154632377046799153605479076441305445417417221 : Int) * 1099511627776 ≤ (1469217479025 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1182964275906172484563592448519899204638591339337043420194470723655488825982468394908572833130831048575776299699003174032163688682763427895354311040283916386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G008082F00AtanPositive.hi) = N3.frac (1469217479025) 1099511627776 := root129_rup_cert (1469217479025 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082F00AtanValue.lo = N3.frac (1469217479023) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082F00AtanValue.hi = N3.frac (1469217479025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1469217479023 : Int) * 1099511627776 = (1469217479023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082F00AtanPositive.lo) = q11EdgeS004G008082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1469217479025 : Int) * 1099511627776 = (1469217479025 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082F00AtanPositive.hi) = q11EdgeS004G008082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082F00 : EV := ⟨⟨((990543757481 : Rat) / 1099511627776), ((495271878743 : Rat) / 549755813888)⟩, ⟨((1117143112661 : Rat) / 1099511627776), ((558571556331 : Rat) / 549755813888)⟩, ⟨((1469217479023 : Rat) / 1099511627776), ((1469217479025 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082F00AtU_exact : edge q11EdgeS004G008082F00U q11EdgeS004G008082Y = q11EdgeS004G008082F00 := by
  refine q11Edge082_exact q11EdgeS004G008082F00U q11EdgeS004G008082Y q11EdgeS004G008082F00LogArgument q11EdgeS004G008082F00AtanArgument q11EdgeS004G008082F00LogValue q11EdgeS004G008082F00AtanValue q11EdgeS004G008082F00
    q11EdgeS004G008082F00LogArgument_exact q11EdgeS004G008082F00AtanArgument_exact q11EdgeS004G008082F00LogValue_exact q11EdgeS004G008082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F00U = N3.frac (229633118547181786629) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (229633118547181786629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229633118547181786629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082F00LogValue.lo = N3.frac (1117143112661) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G008082F00LogValue.hi = N3.frac (558571556331) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1117143112661 : Int) * (1099511627776 : Int) = (1117143112661 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) = N3.frac (1117143112661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (558571556331 : Int) * (549755813888 : Int) = (558571556331 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) = N3.frac (558571556331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082F00AtanValue.lo = N3.frac (1469217479023) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082F00AtanValue.hi = N3.frac (1469217479025) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1117143112661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (17631484885 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) - (1 : Rat)) = N3.frac (17631484885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18795892616363077457879760896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229633118547181786629 : Int) * (17631484885 : Int) * (18795892616363077457879760896000 : Int) = (809754571752009766059301720533 : Int) * 85473823748375605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) - (1 : Rat))) = N3.frac (809754571752009766059301720533) (18795892616363077457879760896000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1469217479023 : Int) * (1174743288522692341117485056 : Int) = (1007709871041169200893515625 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.lo) = N3.frac (1007709871041169200893515625) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18795892616363077457879760896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18795892616363077457879760896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((809754571752009766059301720533 : Int) * 1174743288522692341117485056 + (1007709871041169200893515625 : Int) * 18795892616363077457879760896000) * (18795892616363077457879760896000 : Int) = (16933112508410716980355551720533 : Int) * 18795892616363077457879760896000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.lo)) = N3.frac (16933112508410716980355551720533) (18795892616363077457879760896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((558571556331 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (8815742443 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) - (1 : Rat)) = N3.frac (8815742443) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (229633118547181786629 : Int) * (8815742443 : Int) * (46989731540907693644699402240000 : Int) = (2024386429494840974421845194647 : Int) * 85473823748375605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) - (1 : Rat))) = N3.frac (2024386429494840974421845194647) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1469217479025 : Int) * (1174743288522692341117485056 : Int) = (1007709871042540964958984375 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.hi) = N3.frac (1007709871042540964958984375) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2024386429494840974421845194647 : Int) * 1174743288522692341117485056 + (1007709871042540964958984375 : Int) * 46989731540907693644699402240000) * (46989731540907693644699402240000 : Int) = (42332781271196479572781220194647 : Int) * 46989731540907693644699402240000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.hi)) = N3.frac (42332781271196479572781220194647) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18795892616363077457879760896000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (990543757481 : Int) * 18795892616363077457879760896000 ≤ (16933112508410716980355551720533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15147148153108218056105009348608 rfl
  have hInt80 : (16933112508410716980355551720533 : Int) * 1099511627776 < ((990543757481 : Int)+1) * 18795892616363077457879760896000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3648744463254859401774751547391 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.lo))) = N3.frac (990543757481) 1099511627776 := root129_rdn_cert (990543757481 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46989731540907693644699402240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((990543757486 : Int)-1) * 46989731540907693644699402240000 < (42332781271196479572781220194647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36481907823612031596780765315071 rfl
  have hInt84 : (42332781271196479572781220194647 : Int) * 1099511627776 ≤ (990543757486 : Int) * 46989731540907693644699402240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10507823717295662047918636924928 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.hi))) = N3.frac (990543757486) 1099511627776 := root129_rup_cert (990543757486 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082F00.g.lo = N3.frac (990543757481) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (990543757481 : Int) * 1099511627776 = (990543757481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.lo))) = q11EdgeS004G008082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082F00.g.hi = N3.frac (495271878743) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (990543757486 : Int) * 549755813888 = (495271878743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F00AtanValue.hi))) = q11EdgeS004G008082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082F00.l.lo = N3.frac (1117143112661) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1117143112661 : Int) * 1099511627776 = (1117143112661 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.lo) = q11EdgeS004G008082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082F00.l.hi = N3.frac (558571556331) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (558571556331 : Int) * 549755813888 = (558571556331 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F00LogValue.hi) = q11EdgeS004G008082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082F00.a.lo = N3.frac (1469217479023) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1469217479023 : Int) * 1099511627776 = (1469217479023 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082F00AtanValue.lo = q11EdgeS004G008082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082F00.a.hi = N3.frac (1469217479025) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1469217479025 : Int) * 1099511627776 = (1469217479025 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082F00AtanValue.hi = q11EdgeS004G008082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082F00_exact : edge (q11EdgeS004G008082X + frequencyEdge 0) q11EdgeS004G008082Y = q11EdgeS004G008082F00 := by
  rw [q11EdgeS004G008082F00U_exact]
  exact q11EdgeS004G008082F00AtU_exact

end Li2Lean.P0.Q11Data
end
