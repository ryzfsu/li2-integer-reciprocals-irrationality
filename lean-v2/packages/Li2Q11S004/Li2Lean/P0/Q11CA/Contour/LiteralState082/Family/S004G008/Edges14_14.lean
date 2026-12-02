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
def q11EdgeS004G008082E0U : Rat := ((186896206672993984129 : Rat) / 85473823748375605000)
def q11EdgeS004G008082E0LogArgument : Rat := ((37940970710852645899841094321824703888641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082E0AtanArgument : Rat := ((186896206672993984129 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082E0U_exact : q11EdgeS004G008082X = q11EdgeS004G008082E0U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082E0U = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186896206672993984129 : Int) * 85473823748375605000 = (186896206672993984129 : Int) * 85473823748375605000 := rfl
  have hBridge6 : q11EdgeS004G008082X = q11EdgeS004G008082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G008082E0LogArgument_exact : q11EdgeS004G008082E0U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082E0LogArgument := by
  have hBridge1 : q11EdgeS004G008082E0U = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186896206672993984129 : Int) * (186896206672993984129 : Int) * (7305774546168377558641876159116025000000 : Int) = (34930192068754481041989531821824703888641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082E0U * q11EdgeS004G008082E0U) = N3.frac (34930192068754481041989531821824703888641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0U ^ 2) = (q11EdgeS004G008082E0U * q11EdgeS004G008082E0U) := pow_two q11EdgeS004G008082E0U
  have hBridge8 : (q11EdgeS004G008082E0U ^ 2) = N3.frac (34930192068754481041989531821824703888641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((34930192068754481041989531821824703888641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (37940970710852645899841094321824703888641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082E0U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (37940970710852645899841094321824703888641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082E0LogArgument = N3.frac (37940970710852645899841094321824703888641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37940970710852645899841094321824703888641 : Int) * 7305774546168377558641876159116025000000 = (37940970710852645899841094321824703888641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082E0U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082E0AtanArgument_exact : q11EdgeS004G008082E0U / q11EdgeS004G008082Y = q11EdgeS004G008082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G008082E0U = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186896206672993984129 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (186896206672993984129 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082E0U / q11EdgeS004G008082Y) = N3.frac (186896206672993984129) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082E0AtanArgument = N3.frac (186896206672993984129) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (186896206672993984129 : Int) * 54870562618750000000 = (186896206672993984129 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082E0U / q11EdgeS004G008082Y) = q11EdgeS004G008082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082E0LogK : Int := 2
def q11EdgeS004G008082E0LogDown : Rat := ((713759680819 : Rat) / 549755813888)
def q11EdgeS004G008082E0LogUp : Rat := ((1427519361639 : Rat) / 1099511627776)
def q11EdgeS004G008082E0LogY : Rat := ((164003866931 : Rat) / 1263515494707)
theorem q11EdgeS004G008082E0LogK_exact : logRed q11EdgeS004G008082E0LogArgument = q11EdgeS004G008082E0LogK := by
  have hBridge1 : q11EdgeS004G008082E0LogArgument = N3.frac (37940970710852645899841094321824703888641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-574857533287267808221994457318725623039 : Int) * 37940970710852645899841094321824703888641 + (2985399110735514015489504160669891481472 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082E0LogArgument.num = (37940970710852645899841094321824703888641 : Int) ∧ q11EdgeS004G008082E0LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-574857533287267808221994457318725623039) (2985399110735514015489504160669891481472) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 37940970710852645899841094321824703888641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37940970710852645899841094321824703888641 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37940970710852645899841094321824703888641 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37940970710852645899841094321824703888641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (37940970710852645899841094321824703888641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082E0LogArgument / pow2z (2 : Int)) = N3.frac (37940970710852645899841094321824703888641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29223098184673510234567504636464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29223098184673510234567504636464099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37940970710852645899841094321824703888641 : Int) * 3 ≤ (4 : Int) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3069480606136103238746735580382288334077 rfl
  have hBridge42 : (q11EdgeS004G008082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29223098184673510234567504636464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29223098184673510234567504636464099999999 rfl
  have hInt45 : (2 : Int) * 29223098184673510234567504636464100000000 ≤ (37940970710852645899841094321824703888641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55376715763210917230388273692545911665923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G008082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37940970710852645899841094321824703888641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G008082E0LogDown_exact : rdn (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK) = q11EdgeS004G008082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G008082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogArgument = N3.frac (37940970710852645899841094321824703888641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37940970710852645899841094321824703888641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (37940970710852645899841094321824703888641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK) = N3.frac (37940970710852645899841094321824703888641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29223098184673510234567504636464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1427519361638 : Int) * 29223098184673510234567504636464100000000 ≤ (37940970710852645899841094321824703888641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21406556712350017862793685624667146492416 rfl
  have hInt18 : (37940970710852645899841094321824703888641 : Int) * 1099511627776 < ((1427519361638 : Int)+1) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7816541472323492371773819011796953507583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK)) = N3.frac (1427519361638) 1099511627776 := root129_rdn_cert (1427519361638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082E0LogDown = N3.frac (713759680819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427519361638 : Int) * 549755813888 = (713759680819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK)) = q11EdgeS004G008082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082E0LogUp_exact : rup (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK) = q11EdgeS004G008082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G008082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogArgument = N3.frac (37940970710852645899841094321824703888641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37940970710852645899841094321824703888641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (37940970710852645899841094321824703888641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK) = N3.frac (37940970710852645899841094321824703888641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29223098184673510234567504636464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1427519361639 : Int)-1) * 29223098184673510234567504636464100000000 < (37940970710852645899841094321824703888641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21406556712350017862793685624667146492415 rfl
  have hInt18 : (37940970710852645899841094321824703888641 : Int) * 1099511627776 ≤ (1427519361639 : Int) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7816541472323492371773819011796953507584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK)) = N3.frac (1427519361639) 1099511627776 := root129_rup_cert (1427519361639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082E0LogUp = N3.frac (1427519361639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427519361639 : Int) * 1099511627776 = (1427519361639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082E0LogArgument / pow2z q11EdgeS004G008082E0LogK)) = q11EdgeS004G008082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082E0LogY_exact : logCoordinate q11EdgeS004G008082E0LogDown = q11EdgeS004G008082E0LogY := by
  have hBridge1 : q11EdgeS004G008082E0LogDown = N3.frac (713759680819) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((713759680819 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (164003866931 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082E0LogDown - (1 : Rat)) = N3.frac (164003866931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((713759680819 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1263515494707 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082E0LogDown + (1 : Rat)) = N3.frac (1263515494707) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164003866931 : Int) * 549755813888 * (1263515494707 : Int) = (164003866931 : Int) * 549755813888 * (1263515494707 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082E0LogDown - (1 : Rat)) / (q11EdgeS004G008082E0LogDown + (1 : Rat))) = N3.frac (164003866931) (1263515494707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082E0LogDown = ((q11EdgeS004G008082E0LogDown - (1 : Rat)) / (q11EdgeS004G008082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082E0LogDown = N3.frac (164003866931) (1263515494707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt23 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164003866931 : Int) * 1263515494707 = (164003866931 : Int) * 1263515494707 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082E0LogDown = q11EdgeS004G008082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082E0LogH0 : Rat := ((4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268 : Rat) / 3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865)
def q11EdgeS004G008082E0LogH1 : Rat := ((842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923 : Rat) / 2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385)
def q11EdgeS004G008082E0LogH2 : Rat := ((317130467393431861219052224209933117084234175932008135669385322116287543648 : Rat) / 1566549643878728788352395087942504981420513327781799540043679161723831943865)
def q11EdgeS004G008082E0LogH3 : Rat := ((28408376385059430485765677906272572877149676199975 : Rat) / 196251513007323640698253592641086191838328311691677)
def q11EdgeS004G008082E0LogH4 : Rat := ((1978140097147368310378132 : Rat) / 17561185459011424395174339)
def q11EdgeS004G008082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082E0LogP1 : Rat := ((26897268368321155358761 : Rat) / 1596471405364674945015849)
def q11EdgeS004G008082E0LogP2 : Rat := ((723463045677489787168935014708556906619455121 : Rat) / 2548720948147060268808488216118002491406861190801)
def q11EdgeS004G008082E0LogP3 : Rat := ((19459179694150429216046928006268235282506421444670868013087093665081 : Rat) / 4068960113970724125590636592058454497196138513718959844269296523958005049)
def q11EdgeS004G008082E0LogP4 : Rat := ((523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641 : Rat) / 6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601)
def q11EdgeS004G008082E0LogP5 : Rat := ((14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801 : Rat) / 10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249)
def q11EdgeS004G008082E0LogP6 : Rat := ((378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561 : Rat) / 16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401)
theorem q11EdgeS004G008082E0LogH6_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 6 0 = q11EdgeS004G008082E0LogH6 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082E0LogH5_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 5 1 = q11EdgeS004G008082E0LogH5 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26897268368321155358761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1596471405364674945015849 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH6)) = q11EdgeS004G008082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 5 0 q11EdgeS004G008082E0LogH6 q11EdgeS004G008082E0LogH5 q11EdgeS004G008082E0LogH6_exact hBridge32
theorem q11EdgeS004G008082E0LogH4_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 4 2 = q11EdgeS004G008082E0LogH4 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH4 = N3.frac (1978140097147368310378132) (17561185459011424395174339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17561185459011424395174339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26897268368321155358761 : Int) * (1 : Int) * (17561185459011424395174339 : Int) = (26897268368321155358761 : Int) * 1596471405364674945015849 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH5) = N3.frac (26897268368321155358761) (17561185459011424395174339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17561185459011424395174339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17561185459011424395174339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17561185459011424395174339 + (26897268368321155358761 : Int) * 9) * (17561185459011424395174339 : Int) = (1978140097147368310378132 : Int) * 9 * 17561185459011424395174339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH5)) = N3.frac (1978140097147368310378132) (17561185459011424395174339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17561185459011424395174339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17561185459011424395174339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1978140097147368310378132 : Int) * 17561185459011424395174339 = (1978140097147368310378132 : Int) * 17561185459011424395174339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH5)) = q11EdgeS004G008082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 4 1 q11EdgeS004G008082E0LogH5 q11EdgeS004G008082E0LogH4 q11EdgeS004G008082E0LogH5_exact hBridge32
theorem q11EdgeS004G008082E0LogH3_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 3 3 = q11EdgeS004G008082E0LogH3 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH3 = N3.frac (28408376385059430485765677906272572877149676199975) (196251513007323640698253592641086191838328311691677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E0LogH4 = N3.frac (1978140097147368310378132) (17561185459011424395174339) := rfl
  have hInt19 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17561185459011424395174339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28035930429617662956893370377298027405475473098811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26897268368321155358761 : Int) * (1978140097147368310378132 : Int) * (28035930429617662956893370377298027405475473098811 : Int) = (53206565063109646981758218424935067382029014452 : Int) * 1596471405364674945015849 * 17561185459011424395174339 := rfl
  have hBridge23 : ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH4) = N3.frac (53206565063109646981758218424935067382029014452) (28035930429617662956893370377298027405475473098811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28035930429617662956893370377298027405475473098811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (196251513007323640698253592641086191838328311691677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28035930429617662956893370377298027405475473098811 + (53206565063109646981758218424935067382029014452 : Int) * 7) * (196251513007323640698253592641086191838328311691677 : Int) = (28408376385059430485765677906272572877149676199975 : Int) * 7 * 28035930429617662956893370377298027405475473098811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH4)) = N3.frac (28408376385059430485765677906272572877149676199975) (196251513007323640698253592641086191838328311691677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196251513007323640698253592641086191838328311691677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196251513007323640698253592641086191838328311691677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28408376385059430485765677906272572877149676199975 : Int) * 196251513007323640698253592641086191838328311691677 = (28408376385059430485765677906272572877149676199975 : Int) * 196251513007323640698253592641086191838328311691677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH4)) = q11EdgeS004G008082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 3 2 q11EdgeS004G008082E0LogH4 q11EdgeS004G008082E0LogH3 q11EdgeS004G008082E0LogH4_exact hBridge32
theorem q11EdgeS004G008082E0LogH2_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 2 4 = q11EdgeS004G008082E0LogH2 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH2 = N3.frac (317130467393431861219052224209933117084234175932008135669385322116287543648) (1566549643878728788352395087942504981420513327781799540043679161723831943865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E0LogH3 = N3.frac (28408376385059430485765677906272572877149676199975) (196251513007323640698253592641086191838328311691677) := rfl
  have hInt19 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196251513007323640698253592641086191838328311691677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313309928775745757670479017588500996284102665556359908008735832344766388773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26897268368321155358761 : Int) * (28408376385059430485765677906272572877149676199975 : Int) * (313309928775745757670479017588500996284102665556359908008735832344766388773 : Int) = (764107723537220709714641324286424160026302075129645532129897954304230975 : Int) * 1596471405364674945015849 * 196251513007323640698253592641086191838328311691677 := rfl
  have hBridge23 : ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH3) = N3.frac (764107723537220709714641324286424160026302075129645532129897954304230975) (313309928775745757670479017588500996284102665556359908008735832344766388773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313309928775745757670479017588500996284102665556359908008735832344766388773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1566549643878728788352395087942504981420513327781799540043679161723831943865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313309928775745757670479017588500996284102665556359908008735832344766388773 + (764107723537220709714641324286424160026302075129645532129897954304230975 : Int) * 5) * (1566549643878728788352395087942504981420513327781799540043679161723831943865 : Int) = (317130467393431861219052224209933117084234175932008135669385322116287543648 : Int) * 5 * 313309928775745757670479017588500996284102665556359908008735832344766388773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH3)) = N3.frac (317130467393431861219052224209933117084234175932008135669385322116287543648) (1566549643878728788352395087942504981420513327781799540043679161723831943865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1566549643878728788352395087942504981420513327781799540043679161723831943865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1566549643878728788352395087942504981420513327781799540043679161723831943865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317130467393431861219052224209933117084234175932008135669385322116287543648 : Int) * 1566549643878728788352395087942504981420513327781799540043679161723831943865 = (317130467393431861219052224209933117084234175932008135669385322116287543648 : Int) * 1566549643878728788352395087942504981420513327781799540043679161723831943865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH3)) = q11EdgeS004G008082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 2 3 q11EdgeS004G008082E0LogH3 q11EdgeS004G008082E0LogH2 q11EdgeS004G008082E0LogH3_exact hBridge32
theorem q11EdgeS004G008082E0LogH1_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 1 5 = q11EdgeS004G008082E0LogH1 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH1 = N3.frac (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923) (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E0LogH2 = N3.frac (317130467393431861219052224209933117084234175932008135669385322116287543648) (1566549643878728788352395087942504981420513327781799540043679161723831943865) := rfl
  have hInt19 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1566549643878728788352395087942504981420513327781799540043679161723831943865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26897268368321155358761 : Int) * (317130467393431861219052224209933117084234175932008135669385322116287543648 : Int) * (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) = (8529943289252258360760360531106690501419948371797551591287191594915983969364373600305708886700128 : Int) * 1596471405364674945015849 * 1566549643878728788352395087942504981420513327781799540043679161723831943865 := rfl
  have hBridge23 : ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH2) = N3.frac (8529943289252258360760360531106690501419948371797551591287191594915983969364373600305708886700128) (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 + (8529943289252258360760360531106690501419948371797551591287191594915983969364373600305708886700128 : Int) * 3) * (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) = (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923 : Int) * 3 * 2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH2)) = N3.frac (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923) (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923 : Int) * 2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 = (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923 : Int) * 2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH2)) = q11EdgeS004G008082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 1 4 q11EdgeS004G008082E0LogH2 q11EdgeS004G008082E0LogH1 q11EdgeS004G008082E0LogH2_exact hBridge32
theorem q11EdgeS004G008082E0LogH0_exact : hsum (q11EdgeS004G008082E0LogY ^ 2) 0 6 = q11EdgeS004G008082E0LogH0 := by
  have hBridge1 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt2 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge6 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge8 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E0LogH0 = N3.frac (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268) (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E0LogH1 = N3.frac (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923) (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385) := rfl
  have hInt19 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26897268368321155358761 : Int) * (842180513801453992894416718541383283430821976783660060342292080823227964707855863826096700521138923 : Int) * (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) = (22652355294288306700537720836444950034424820781397803899188783597705404656467464872420825532338546716911632410480386154403 : Int) * 1596471405364674945015849 * 2500951711536605203600969074030829778788206085235587526253014667684935942215474470677372974903316385 := rfl
  have hBridge23 : ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH1) = N3.frac (22652355294288306700537720836444950034424820781397803899188783597705404656467464872420825532338546716911632410480386154403) (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 + (22652355294288306700537720836444950034424820781397803899188783597705404656467464872420825532338546716911632410480386154403 : Int) * 1) * (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) = (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268 : Int) * 1 * 3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH1)) = N3.frac (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268) (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268 : Int) * 3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 = (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268 : Int) * 3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082E0LogY ^ 2) * q11EdgeS004G008082E0LogH1)) = q11EdgeS004G008082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 0 5 q11EdgeS004G008082E0LogH1 q11EdgeS004G008082E0LogH0 q11EdgeS004G008082E0LogH1_exact hBridge32
theorem q11EdgeS004G008082E0LogP0_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082E0LogP0 := by
  have hBridge1 : q11EdgeS004G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082E0LogP1_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082E0LogP1 := by
  have hBridge1 : q11EdgeS004G008082E0LogP1 = N3.frac (26897268368321155358761) (1596471405364674945015849) := rfl
  have hBridge2 : q11EdgeS004G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt4 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge8 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge10 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26897268368321155358761 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1 * 1596471405364674945015849 := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogP0 * (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26897268368321155358761 : Int) * 1596471405364674945015849 = (26897268368321155358761 : Int) * 1596471405364674945015849 := rfl
  have hBridge19 : (q11EdgeS004G008082E0LogP0 * (q11EdgeS004G008082E0LogY ^ 2)) = q11EdgeS004G008082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 0 q11EdgeS004G008082E0LogP0 q11EdgeS004G008082E0LogP1 q11EdgeS004G008082E0LogP0_exact hBridge19
theorem q11EdgeS004G008082E0LogP2_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082E0LogP2 := by
  have hBridge1 : q11EdgeS004G008082E0LogP2 = N3.frac (723463045677489787168935014708556906619455121) (2548720948147060268808488216118002491406861190801) := rfl
  have hBridge2 : q11EdgeS004G008082E0LogP1 = N3.frac (26897268368321155358761) (1596471405364674945015849) := rfl
  have hBridge3 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt4 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge8 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge10 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge9.trans hBridge8
  have hInt11 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2548720948147060268808488216118002491406861190801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26897268368321155358761 : Int) * (26897268368321155358761 : Int) * (2548720948147060268808488216118002491406861190801 : Int) = (723463045677489787168935014708556906619455121 : Int) * 1596471405364674945015849 * 1596471405364674945015849 := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogP1 * (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (723463045677489787168935014708556906619455121) (2548720948147060268808488216118002491406861190801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2548720948147060268808488216118002491406861190801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2548720948147060268808488216118002491406861190801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723463045677489787168935014708556906619455121 : Int) * 2548720948147060268808488216118002491406861190801 = (723463045677489787168935014708556906619455121 : Int) * 2548720948147060268808488216118002491406861190801 := rfl
  have hBridge19 : (q11EdgeS004G008082E0LogP1 * (q11EdgeS004G008082E0LogY ^ 2)) = q11EdgeS004G008082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 1 q11EdgeS004G008082E0LogP1 q11EdgeS004G008082E0LogP2 q11EdgeS004G008082E0LogP1_exact hBridge19
theorem q11EdgeS004G008082E0LogP3_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082E0LogP3 := by
  have hBridge1 : q11EdgeS004G008082E0LogP3 = N3.frac (19459179694150429216046928006268235282506421444670868013087093665081) (4068960113970724125590636592058454497196138513718959844269296523958005049) := rfl
  have hBridge2 : q11EdgeS004G008082E0LogP2 = N3.frac (723463045677489787168935014708556906619455121) (2548720948147060268808488216118002491406861190801) := rfl
  have hBridge3 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt4 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge8 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge10 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge9.trans hBridge8
  have hInt11 : (2548720948147060268808488216118002491406861190801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4068960113970724125590636592058454497196138513718959844269296523958005049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (723463045677489787168935014708556906619455121 : Int) * (26897268368321155358761 : Int) * (4068960113970724125590636592058454497196138513718959844269296523958005049 : Int) = (19459179694150429216046928006268235282506421444670868013087093665081 : Int) * 2548720948147060268808488216118002491406861190801 * 1596471405364674945015849 := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogP2 * (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (19459179694150429216046928006268235282506421444670868013087093665081) (4068960113970724125590636592058454497196138513718959844269296523958005049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4068960113970724125590636592058454497196138513718959844269296523958005049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4068960113970724125590636592058454497196138513718959844269296523958005049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19459179694150429216046928006268235282506421444670868013087093665081 : Int) * 4068960113970724125590636592058454497196138513718959844269296523958005049 = (19459179694150429216046928006268235282506421444670868013087093665081 : Int) * 4068960113970724125590636592058454497196138513718959844269296523958005049 := rfl
  have hBridge19 : (q11EdgeS004G008082E0LogP2 * (q11EdgeS004G008082E0LogY ^ 2)) = q11EdgeS004G008082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 2 q11EdgeS004G008082E0LogP2 q11EdgeS004G008082E0LogP3 q11EdgeS004G008082E0LogP2_exact hBridge19
theorem q11EdgeS004G008082E0LogP4_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082E0LogP4 := by
  have hBridge1 : q11EdgeS004G008082E0LogP4 = N3.frac (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641) (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601) := rfl
  have hBridge2 : q11EdgeS004G008082E0LogP3 = N3.frac (19459179694150429216046928006268235282506421444670868013087093665081) (4068960113970724125590636592058454497196138513718959844269296523958005049) := rfl
  have hBridge3 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt4 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge8 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge10 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge9.trans hBridge8
  have hInt11 : (4068960113970724125590636592058454497196138513718959844269296523958005049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19459179694150429216046928006268235282506421444670868013087093665081 : Int) * (26897268368321155358761 : Int) * (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 : Int) = (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641 : Int) * 4068960113970724125590636592058454497196138513718959844269296523958005049 * 1596471405364674945015849 := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogP3 * (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641) (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641 : Int) * 6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 = (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641 : Int) * 6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 := rfl
  have hBridge19 : (q11EdgeS004G008082E0LogP3 * (q11EdgeS004G008082E0LogY ^ 2)) = q11EdgeS004G008082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 3 q11EdgeS004G008082E0LogP3 q11EdgeS004G008082E0LogP4 q11EdgeS004G008082E0LogP3_exact hBridge19
theorem q11EdgeS004G008082E0LogP5_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082E0LogP5 := by
  have hBridge1 : q11EdgeS004G008082E0LogP5 = N3.frac (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801) (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249) := rfl
  have hBridge2 : q11EdgeS004G008082E0LogP4 = N3.frac (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641) (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601) := rfl
  have hBridge3 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt4 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge8 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge10 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge9.trans hBridge8
  have hInt11 : (6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (523398778460949674222271722014553597729406526839574308345860030995144632266955898933124641 : Int) * (26897268368321155358761 : Int) * (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 : Int) = (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801 : Int) * 6495978471523649879483036555924233191657678143469058509748090045934898551209024599162007727021601 * 1596471405364674945015849 := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogP4 * (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801) (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801 : Int) * 10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 = (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801 : Int) * 10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 := rfl
  have hBridge19 : (q11EdgeS004G008082E0LogP4 * (q11EdgeS004G008082E0LogY ^ 2)) = q11EdgeS004G008082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 4 q11EdgeS004G008082E0LogP4 q11EdgeS004G008082E0LogP5 q11EdgeS004G008082E0LogP4_exact hBridge19
theorem q11EdgeS004G008082E0LogP6_exact : (q11EdgeS004G008082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082E0LogP6 := by
  have hBridge1 : q11EdgeS004G008082E0LogP6 = N3.frac (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561) (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401) := rfl
  have hBridge2 : q11EdgeS004G008082E0LogP5 = N3.frac (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801) (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249) := rfl
  have hBridge3 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hInt4 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge8 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge10 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge9.trans hBridge8
  have hInt11 : (10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14077997407915633718170309641696561468387772020116875882583357877930536393782321286249715992217888789227084329801 : Int) * (26897268368321155358761 : Int) * (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 : Int) = (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561 : Int) * 10370643879652034405753389892897632948437953514451620820736603073840209838258490032384485234920195858632701018952510354249 * 1596471405364674945015849 := rfl
  have hBridge15 : (q11EdgeS004G008082E0LogP5 * (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561) (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561 : Int) * 16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 = (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561 : Int) * 16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 := rfl
  have hBridge19 : (q11EdgeS004G008082E0LogP5 * (q11EdgeS004G008082E0LogY ^ 2)) = q11EdgeS004G008082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0LogY ^ 2) 5 q11EdgeS004G008082E0LogP5 q11EdgeS004G008082E0LogP6 q11EdgeS004G008082E0LogP5_exact hBridge19
def q11EdgeS004G008082E0LogPositive : QI := ⟨((1811298600429 : Rat) / 1099511627776), ((452824650111 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082E0LogPositive_exact : logPos q11EdgeS004G008082E0LogArgument q11EdgeS004G008082E0LogK = q11EdgeS004G008082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082E0LogArgument q11EdgeS004G008082E0LogK q11EdgeS004G008082E0LogDown q11EdgeS004G008082E0LogUp q11EdgeS004G008082E0LogY q11EdgeS004G008082E0LogH0 q11EdgeS004G008082E0LogP6 q11EdgeS004G008082E0LogPositive
    q11EdgeS004G008082E0LogDown_exact q11EdgeS004G008082E0LogUp_exact q11EdgeS004G008082E0LogY_exact q11EdgeS004G008082E0LogH0_exact q11EdgeS004G008082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E0LogDown = N3.frac (713759680819) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082E0LogUp = N3.frac (1427519361639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082E0LogY = N3.frac (164003866931) (1263515494707) := rfl
  have hBridge7 : q11EdgeS004G008082E0LogH0 = N3.frac (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268) (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865) := rfl
  have hBridge8 : q11EdgeS004G008082E0LogP6 = N3.frac (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561) (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (713759680819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713759680818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1263515494707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263515494706 rfl
  have hInt15 : (0 : Int) * 1263515494707 ≤ (164003866931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164003866931 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G008082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164003866931 : Int) * (4015350248960321552915592829602033635183036923845271819882780967026186192385986127340447640976613952290501524707196872540268 : Int) * (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) = (658532967911846297063340161501029681991544987486779540381579809734382139088500834217554795844701457514409394713331724622113481011077508 : Int) * 1263515494707 * 3992697893666033246215055108765588685148612103063874015983592183428480787729518662468026815444275405573589892296716486385865 := rfl
  have hBridge21 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0) = N3.frac (658532967911846297063340161501029681991544987486779540381579809734382139088500834217554795844701457514409394713331724622113481011077508) (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (658532967911846297063340161501029681991544987486779540381579809734382139088500834217554795844701457514409394713331724622113481011077508 : Int) * (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) = (1317065935823692594126680323002059363983089974973559080763159619468764278177001668435109591689402915028818789426663449244226962022155016 : Int) * 1 * 5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) = N3.frac (1317065935823692594126680323002059363983089974973559080763159619468764278177001668435109591689402915028818789426663449244226962022155016) (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20919313940009575982162318952426856499047791475262563020512599869205302614606867388764962315878686917096891066845355313408348923023814668571487168370772221507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164003866931 : Int) * (378659674369236391928592069770349990795511568877765269222977546956506188656528859270039887868890848809934569671011141214603241398736561 : Int) * (20919313940009575982162318952426856499047791475262563020512599869205302614606867388764962315878686917096891066845355313408348923023814668571487168370772221507 : Int) = (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * 1263515494707 * 16556436409084648265452511046731913830419817865055600014603612497434517869806718218852021877264219325727625785296404036976369099342062927909492401 := rfl
  have hBridge31 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) = N3.frac (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291) (20919313940009575982162318952426856499047791475262563020512599869205302614606867388764962315878686917096891066845355313408348923023814668571487168370772221507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1263515494707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (164003866931 : Int) * (164003866931 : Int) * (1596471405364674945015849 : Int) = (26897268368321155358761 : Int) * 1263515494707 * 1263515494707 := rfl
  have hBridge36 : (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) = N3.frac (26897268368321155358761) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G008082E0LogY ^ 2) = (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogY) := pow_two q11EdgeS004G008082E0LogY
  have hBridge38 : (q11EdgeS004G008082E0LogY ^ 2) = N3.frac (26897268368321155358761) (1596471405364674945015849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1596471405364674945015849 - (26897268368321155358761 : Int) * 1) * (1596471405364674945015849 : Int) = (1569574136996353789657088 : Int) * 1 * 1596471405364674945015849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2)) = N3.frac (1569574136996353789657088) (1596471405364674945015849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (20919313940009575982162318952426856499047791475262563020512599869205302614606867388764962315878686917096891066845355313408348923023814668571487168370772221507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1596471405364674945015849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20566866411519661949293992342006331762983919196188065026386629767768132413237240292105018805876184122876386246370680655474346071154469679709105317857967734784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1569574136996353789657088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * 1596471405364674945015849 * (20566866411519661949293992342006331762983919196188065026386629767768132413237240292105018805876184122876386246370680655474346071154469679709105317857967734784 : Int) = (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * 20919313940009575982162318952426856499047791475262563020512599869205302614606867388764962315878686917096891066845355313408348923023814668571487168370772221507 * (1569574136996353789657088 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))) = N3.frac (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291) (20566866411519661949293992342006331762983919196188065026386629767768132413237240292105018805876184122876386246370680655474346071154469679709105317857967734784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (20566866411519661949293992342006331762983919196188065026386629767768132413237240292105018805876184122876386246370680655474346071154469679709105317857967734784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * (10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 : Int) = (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * 1 * 20566866411519661949293992342006331762983919196188065026386629767768132413237240292105018805876184122876386246370680655474346071154469679709105317857967734784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2)))) = N3.frac (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291) (10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G008082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G008082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G008082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1427519361639 : Int) * 549755813888 - (713759680819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G008082E0LogUp - q11EdgeS004G008082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1427519361638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (713759680819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1427519361638 : Int) = (1 : Int) * 1099511627776 * (713759680819 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G008082E0LogUp - q11EdgeS004G008082E0LogDown) / q11EdgeS004G008082E0LogDown) = N3.frac (1) (1427519361638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1319707261405844975079697841945406288124801481755400839193142076765121829849389585410072040043721814551234784142118675392937206232411804448000924562552929648640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1317065935823692594126680323002059363983089974973559080763159619468764278177001668435109591689402915028818789426663449244226962022155016 : Int) * 10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 - (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * 5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555) * (1319707261405844975079697841945406288124801481755400839193142076765121829849389585410072040043721814551234784142118675392937206232411804448000924562552929648640 : Int) = (344538771589991519498281554687323422970821843433409505028886804579806939519295114315763840687592473784295404459931561957755727160147946673070649164434604108223 : Int) * 5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 * 10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) = N3.frac (344538771589991519498281554687323422970821843433409505028886804579806939519295114315763840687592473784295404459931561957755727160147946673070649164434604108223) (1319707261405844975079697841945406288124801481755400839193142076765121829849389585410072040043721814551234784142118675392937206232411804448000924562552929648640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G008082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1319707261405844975079697841945406288124801481755400839193142076765121829849389585410072040043721814551234784142118675392937206232411804448000924562552929648640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (125857092037758347995729240603008869945984028029956897658647735287201102242411573925978855137226277785418966688358180560392113326302700466919033485656064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((344538771589991519498281554687323422970821843433409505028886804579806939519295114315763840687592473784295404459931561957755727160147946673070649164434604108223 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1319707261405844975079697841945406288124801481755400839193142076765121829849389585410072040043721814551234784142118675392937206232411804448000924562552929648640) * (125857092037758347995729240603008869945984028029956897658647735287201102242411573925978855137226277785418966688358180560392113326302700466919033485656064000000000000000000000 : Int) = (207332754746044908632385478729923602370523880401821463085943472166415517668701149455062899858087392166778809363011916019191651647945603978850935122669748960892769317388068751 : Int) * 1319707261405844975079697841945406288124801481755400839193142076765121829849389585410072040043721814551234784142118675392937206232411804448000924562552929648640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogK : Rat) * L2.lo)) = N3.frac (207332754746044908632385478729923602370523880401821463085943472166415517668701149455062899858087392166778809363011916019191651647945603978850935122669748960892769317388068751) (125857092037758347995729240603008869945984028029956897658647735287201102242411573925978855137226277785418966688358180560392113326302700466919033485656064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1317065935823692594126680323002059363983089974973559080763159619468764278177001668435109591689402915028818789426663449244226962022155016 : Int) * 10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 + (62101650847388036581939376264798347619724154174300056218298599378655645009103340700084847565111735942788148875141259651978239716319661261768564291 : Int) * 5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555) * (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 : Int) = (1033616314817792829647333452230063588636360257967416113800871457027510740079450189604301094401842753978022250055741560507125951412467084600778086664865606828739 : Int) * 5044835654331034878933724491063220479613630285217198447725431302839575189861507828115277855286215427064467497859220579727559045967116555 * 10283433205759830974646996171003165881491959598094032513193314883884066206618620146052509402938092061438193123185340327737173035577234839854552658928983867392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) = N3.frac (1033616314817792829647333452230063588636360257967416113800871457027510740079450189604301094401842753978022250055741560507125951412467084600778086664865606828739) (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1427519361638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1033616314817792829647333452230063588636360257967416113800871457027510740079450189604301094401842753978022250055741560507125951412467084600778086664865606828739 : Int) * 1427519361638 + (1 : Int) * 3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920) * (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 : Int) = (1033616314820566257378411411342109113889555877324648494830099363534995244787698592468299579763891151764442386501034688339056870119920528017397315630644190544579 : Int) * 3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 * 1427519361638 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogUp - q11EdgeS004G008082E0LogDown) / q11EdgeS004G008082E0LogDown)) = N3.frac (1033616314820566257378411411342109113889555877324648494830099363534995244787698592468299579763891151764442386501034688339056870119920528017397315630644190544579) (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G008082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (377571276113275043987187721809026609837952084089870692975943205861603306727234721777936565411678833356256900065074541681176339978908101400757100456968192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1033616314820566257378411411342109113889555877324648494830099363534995244787698592468299579763891151764442386501034688339056870119920528017397315630644190544579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920) * (377571276113275043987187721809026609837952084089870692975943205861603306727234721777936565411678833356256900065074541681176339978908101400757100456968192000000000000000000000 : Int) = (621998264242959526282773214644415383644657324463148373773229181937908779803681506796966538155367415216844969707526189699677873315450257223355382517851971591864671701417986387 : Int) * 3959121784217534925239093525836218864374404445266202517579426230295365489548168756230216120131165443653704352426356026178811618697235413344002773687658788945920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogUp - q11EdgeS004G008082E0LogDown) / q11EdgeS004G008082E0LogDown)) + ((q11EdgeS004G008082E0LogK : Rat) * L2.hi)) = N3.frac (621998264242959526282773214644415383644657324463148373773229181937908779803681506796966538155367415216844969707526189699677873315450257223355382517851971591864671701417986387) (377571276113275043987187721809026609837952084089870692975943205861603306727234721777936565411678833356256900065074541681176339978908101400757100456968192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (125857092037758347995729240603008869945984028029956897658647735287201102242411573925978855137226277785418966688358180560392113326302700466919033485656064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1811298600429 : Int) * 125857092037758347995729240603008869945984028029956897658647735287201102242411573925978855137226277785418966688358180560392113326302700466919033485656064000000000000000000000 ≤ (207332754746044908632385478729923602370523880401821463085943472166415517668701149455062899858087392166778809363011916019191651647945603978850935122669748960892769317388068751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50491641215840934782358983102733222637827018656173351979042142753072187101895233526854269547292407253876011454913179760982768156203788556171748807641902349823853093009227776 rfl
  have hInt114 : (207332754746044908632385478729923602370523880401821463085943472166415517668701149455062899858087392166778809363011916019191651647945603978850935122669748960892769317388068751 : Int) * 1099511627776 < ((1811298600429 : Int)+1) * 125857092037758347995729240603008869945984028029956897658647735287201102242411573925978855137226277785418966688358180560392113326302700466919033485656064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75365450821917413213370257500275647308157009373783545679605592534128915140516340399124585589933870531542955233445000799409345170098911910747284678014161650176146906990772223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogK : Rat) * L2.lo))) = N3.frac (1811298600429) 1099511627776 := root129_rdn_cert (1811298600429 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (377571276113275043987187721809026609837952084089870692975943205861603306727234721777936565411678833356256900065074541681176339978908101400757100456968192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1811298600444 : Int)-1) * 377571276113275043987187721809026609837952084089870692975943205861603306727234721777936565411678833356256900065074541681176339978908101400757100456968192000000000000000000000 < (621998264242959526282773214644415383644657324463148373773229181937908779803681506796966538155367415216844969707526189699677873315450257223355382517851971591864671701417986387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170401183745448764929872975405077448919420153042005479478237216246708947870092739603446111227737153128298503259410150239234043503714718433312747413926045533933659734579085311 rfl
  have hInt118 : (621998264242959526282773214644415383644657324463148373773229181937908779803681506796966538155367415216844969707526189699677873315450257223355382517851971591864671701417986387 : Int) * 1099511627776 ≤ (1811298600444 : Int) * 377571276113275043987187721809026609837952084089870692975943205861603306727234721777936565411678833356256900065074541681176339978908101400757100456968192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207170092367826279057314746403949160918531931047865213497705989614894358857141982174490454183941680227958396805664391441942296475193382967444353043042146466066340265420914688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogUp - q11EdgeS004G008082E0LogDown) / q11EdgeS004G008082E0LogDown)) + ((q11EdgeS004G008082E0LogK : Rat) * L2.hi))) = N3.frac (1811298600444) 1099511627776 := root129_rup_cert (1811298600444 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G008082E0LogPositive.lo = N3.frac (1811298600429) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G008082E0LogPositive.hi = N3.frac (452824650111) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1811298600429 : Int) * 1099511627776 = (1811298600429 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogK : Rat) * L2.lo))) = q11EdgeS004G008082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1811298600444 : Int) * 274877906944 = (452824650111 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082E0LogY * q11EdgeS004G008082E0LogP6) / ((1 : Rat) - (q11EdgeS004G008082E0LogY ^ 2))))) + ((q11EdgeS004G008082E0LogUp - q11EdgeS004G008082E0LogDown) / q11EdgeS004G008082E0LogDown)) + ((q11EdgeS004G008082E0LogK : Rat) * L2.hi))) = q11EdgeS004G008082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G008082E0LogValue : QI := ⟨((1811298600429 : Rat) / 1099511627776), ((452824650111 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082E0LogValue_exact : logI q11EdgeS004G008082E0LogArgument = q11EdgeS004G008082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082E0LogArgument q11EdgeS004G008082E0LogK q11EdgeS004G008082E0LogPositive q11EdgeS004G008082E0LogValue q11EdgeS004G008082E0LogK_exact q11EdgeS004G008082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E0LogArgument = N3.frac (37940970710852645899841094321824703888641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (37940970710852645899841094321824703888641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37940970710852645899841094321824703888640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082E0LogPositive.lo = N3.frac (1811298600429) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G008082E0LogPositive.hi = N3.frac (452824650111) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G008082E0LogValue.lo = N3.frac (1811298600429) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G008082E0LogValue.hi = N3.frac (452824650111) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1811298600429 : Int) * 1099511627776 = (1811298600429 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G008082E0LogPositive.lo = q11EdgeS004G008082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (452824650111 : Int) * 274877906944 = (452824650111 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G008082E0LogPositive.hi = q11EdgeS004G008082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082E0AtanMagnitude : Rat := ((186896206672993984129 : Rat) / 54870562618750000000)
def q11EdgeS004G008082E0AtanReduced : Rat := ((54870562618750000000 : Rat) / 186896206672993984129)
def q11EdgeS004G008082E0AtanRatio : Rat := ((32586043802006015871 : Rat) / 802455389310725936516)
def q11EdgeS004G008082E0AtanDown : Rat := ((22324439801 : Rat) / 549755813888)
def q11EdgeS004G008082E0AtanUp : Rat := ((44648879603 : Rat) / 1099511627776)
def q11EdgeS004G008082E0AtanIndex : Nat := 1
theorem q11EdgeS004G008082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082E0AtanArgument = q11EdgeS004G008082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082E0AtanArgument = N3.frac (186896206672993984129) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (186896206672993984129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186896206672993984129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082E0AtanMagnitude = N3.frac (186896206672993984129) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186896206672993984129 : Int) * 54870562618750000000 = (186896206672993984129 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082E0AtanArgument = q11EdgeS004G008082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082E0AtanMagnitude = q11EdgeS004G008082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G008082E0AtanMagnitude = N3.frac (186896206672993984129) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (186896206672993984129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132025644054243984128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (186896206672993984129 : Int) = (54870562618750000000 : Int) * 1 * (186896206672993984129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082E0AtanMagnitude) = N3.frac (54870562618750000000) (186896206672993984129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082E0AtanReduced = N3.frac (54870562618750000000) (186896206672993984129) := rfl
  have hInt14 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 186896206672993984129 = (54870562618750000000 : Int) * 186896206672993984129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082E0AtanMagnitude) = q11EdgeS004G008082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082E0AtanIndex_exact : atIdx q11EdgeS004G008082E0AtanReduced = q11EdgeS004G008082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G008082E0AtanReduced = N3.frac (54870562618750000000) (186896206672993984129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (186896206672993984129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186896206672993984128 rfl
  have hInt12 : (1 : Int) * 186896206672993984129 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252068294277006015871 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (186896206672993984129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186896206672993984128 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54870562618750000000 : Int) * 8 < (3 : Int) * 186896206672993984129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121724119068981952386 rfl
  have hBridge25 : q11EdgeS004G008082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082E0AtanIndex]
theorem q11EdgeS004G008082E0AtanRatio_exact : (q11EdgeS004G008082E0AtanReduced - (q11EdgeS004G008082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082E0AtanReduced * ((q11EdgeS004G008082E0AtanIndex : Rat) / 4)) = q11EdgeS004G008082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G008082E0AtanReduced = N3.frac (54870562618750000000) (186896206672993984129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747584826691975936516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 4 - (1 : Int) * 186896206672993984129) * (747584826691975936516 : Int) = (32586043802006015871 : Int) * 186896206672993984129 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082E0AtanReduced - ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (32586043802006015871) (747584826691975936516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (186896206672993984129 : Int) = (13717640654687500000 : Int) * 186896206672993984129 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082E0AtanReduced * ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (13717640654687500000) (186896206672993984129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 186896206672993984129 + (13717640654687500000 : Int) * 1) * (186896206672993984129 : Int) = (200613847327681484129 : Int) * 1 * 186896206672993984129 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082E0AtanReduced * ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (200613847327681484129) (186896206672993984129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (747584826691975936516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (186896206672993984129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802455389310725936516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200613847327681484129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32586043802006015871 : Int) * 186896206672993984129 * (802455389310725936516 : Int) = (32586043802006015871 : Int) * 747584826691975936516 * (200613847327681484129 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082E0AtanReduced - ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082E0AtanReduced * ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32586043802006015871) (802455389310725936516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082E0AtanRatio = N3.frac (32586043802006015871) (802455389310725936516) := rfl
  have hInt35 : (802455389310725936516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (802455389310725936516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32586043802006015871 : Int) * 802455389310725936516 = (32586043802006015871 : Int) * 802455389310725936516 := rfl
  have hBridge38 : ((q11EdgeS004G008082E0AtanReduced - ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082E0AtanReduced * ((q11EdgeS004G008082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082E0AtanDown_exact : rdn q11EdgeS004G008082E0AtanRatio = q11EdgeS004G008082E0AtanDown := by
  have hBridge1 : q11EdgeS004G008082E0AtanRatio = N3.frac (32586043802006015871) (802455389310725936516) := rfl
  have hInt2 : 0 < (802455389310725936516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44648879602 : Int) * 802455389310725936516 ≤ (32586043802006015871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213030257746121086264 rfl
  have hInt4 : (32586043802006015871 : Int) * 1099511627776 < ((44648879602 : Int)+1) * 802455389310725936516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589425131564604850251 rfl
  have hBridge5 : (rdn q11EdgeS004G008082E0AtanRatio) = N3.frac (44648879602) 1099511627776 := root129_rdn_cert (44648879602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44648879602 : Int) * 549755813888 = (22324439801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082E0AtanRatio) = q11EdgeS004G008082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082E0AtanUp_exact : rup q11EdgeS004G008082E0AtanRatio = q11EdgeS004G008082E0AtanUp := by
  have hBridge1 : q11EdgeS004G008082E0AtanRatio = N3.frac (32586043802006015871) (802455389310725936516) := rfl
  have hInt2 : 0 < (802455389310725936516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44648879603 : Int)-1) * 802455389310725936516 < (32586043802006015871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213030257746121086263 rfl
  have hInt4 : (32586043802006015871 : Int) * 1099511627776 ≤ (44648879603 : Int) * 802455389310725936516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589425131564604850252 rfl
  have hBridge5 : (rup q11EdgeS004G008082E0AtanRatio) = N3.frac (44648879603) 1099511627776 := root129_rup_cert (44648879603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082E0AtanUp = N3.frac (44648879603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44648879603 : Int) * 1099511627776 = (44648879603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082E0AtanRatio) = q11EdgeS004G008082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082E0AtanH0 : Rat := ((8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G008082E0AtanH1 : Rat := ((9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G008082E0AtanH2 : Rat := ((19109135353453608525128725790004011771355176894980865456574759325393223317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G008082E0AtanH3 : Rat := ((9031458804214324464904393590569789233244824060639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G008082E0AtanH4 : Rat := ((3320060578428373974165575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G008082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082E0AtanP1 : Rat := ((498380612428472919601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G008082E0AtanP2 : Rat := ((248383234844579735975935394455405009999201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G008082E0AtanP3 : Rat := ((123789388698806863512283014104596929130528885920292251147238801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G008082E0AtanP4 : Rat := ((61694231351857649098452889320979069931790523068490033517152058372760362794020638401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G008082E0AtanP5 : Rat := ((30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G008082E0AtanP6 : Rat := ((15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G008082E0AtanH6_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 6 0 = q11EdgeS004G008082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082E0AtanH5_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 5 1 = q11EdgeS004G008082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-498380612428472919601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH6)) = q11EdgeS004G008082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E0AtanDown ^ 2) 5 0 q11EdgeS004G008082E0AtanH6 q11EdgeS004G008082E0AtanH5 q11EdgeS004G008082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21cfe7297611b431 : q11EdgeS004G008082E0AtanH4 = N3.frac (3320060578428373974165575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanH4_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 4 2 = q11EdgeS004G008082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH4 = N3.frac (3320060578428373974165575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21cfe7297611b431
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-498380612428472919601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-498380612428472919601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH5) = N3.frac (-498380612428472919601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-498380612428472919601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320060578428373974165575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH5)) = N3.frac (3320060578428373974165575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320060578428373974165575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320060578428373974165575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH5)) = q11EdgeS004G008082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E0AtanDown ^ 2) 4 1 q11EdgeS004G008082E0AtanH5 q11EdgeS004G008082E0AtanH4 q11EdgeS004G008082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_88c3a07456f85b23 : q11EdgeS004G008082E0AtanH3 = N3.frac (9031458804214324464904393590569789233244824060639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanH3_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 3 3 = q11EdgeS004G008082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH3 = N3.frac (9031458804214324464904393590569789233244824060639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_88c3a07456f85b23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E0AtanH4 = N3.frac (3320060578428373974165575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21cfe7297611b431
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-498380612428472919601 : Int) * (3320060578428373974165575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1654653824376763068700901694601707268036935575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH4) = N3.frac (-1654653824376763068700901694601707268036935575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1654653824376763068700901694601707268036935575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031458804214324464904393590569789233244824060639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH4)) = N3.frac (9031458804214324464904393590569789233244824060639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031458804214324464904393590569789233244824060639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031458804214324464904393590569789233244824060639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH4)) = q11EdgeS004G008082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E0AtanDown ^ 2) 3 2 q11EdgeS004G008082E0AtanH4 q11EdgeS004G008082E0AtanH3 q11EdgeS004G008082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea0d16c31c80a679 : q11EdgeS004G008082E0AtanH2 = N3.frac (19109135353453608525128725790004011771355176894980865456574759325393223317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanH2_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 2 4 = q11EdgeS004G008082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH2 = N3.frac (19109135353453608525128725790004011771355176894980865456574759325393223317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ea0d16c31c80a679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E0AtanH3 = N3.frac (9031458804214324464904393590569789233244824060639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_88c3a07456f85b23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-498380612428472919601 : Int) * (9031458804214324464904393590569789233244824060639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4501103969966858728083492045580556567859435175089214867151564595685039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH3) = N3.frac (-4501103969966858728083492045580556567859435175089214867151564595685039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4501103969966858728083492045580556567859435175089214867151564595685039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19109135353453608525128725790004011771355176894980865456574759325393223317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH3)) = N3.frac (19109135353453608525128725790004011771355176894980865456574759325393223317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19109135353453608525128725790004011771355176894980865456574759325393223317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19109135353453608525128725790004011771355176894980865456574759325393223317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH3)) = q11EdgeS004G008082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E0AtanDown ^ 2) 2 3 q11EdgeS004G008082E0AtanH3 q11EdgeS004G008082E0AtanH2 q11EdgeS004G008082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25fc6a2562c996b0 : q11EdgeS004G008082E0AtanH1 = N3.frac (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanH1_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 1 5 = q11EdgeS004G008082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH1 = N3.frac (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25fc6a2562c996b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E0AtanH2 = N3.frac (19109135353453608525128725790004011771355176894980865456574759325393223317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ea0d16c31c80a679
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-498380612428472919601 : Int) * (19109135353453608525128725790004011771355176894980865456574759325393223317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9523622580432792746307026461273191582659161275464147759075657161550536786654265576015179536517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH2) = N3.frac (-9523622580432792746307026461273191582659161275464147759075657161550536786654265576015179536517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9523622580432792746307026461273191582659161275464147759075657161550536786654265576015179536517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH2)) = N3.frac (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH2)) = q11EdgeS004G008082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E0AtanDown ^ 2) 1 4 q11EdgeS004G008082E0AtanH2 q11EdgeS004G008082E0AtanH1 q11EdgeS004G008082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85bad45dafea2bd1 : q11EdgeS004G008082E0AtanH0 = N3.frac (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanH0_exact : hsum (-q11EdgeS004G008082E0AtanDown ^ 2) 0 6 = q11EdgeS004G008082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge8 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (-498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E0AtanH0 = N3.frac (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85bad45dafea2bd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E0AtanH1 = N3.frac (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25fc6a2562c996b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-498380612428472919601 : Int) * (9627449137140860743059357311920885762972511632950840341650428471880104866637720090972895798634363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4798133997092235347433570097614615066413736451197985695064412267971202864338170783058080151268994583568568103294849163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH1) = N3.frac (-4798133997092235347433570097614615066413736451197985695064412267971202864338170783058080151268994583568568103294849163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4798133997092235347433570097614615066413736451197985695064412267971202864338170783058080151268994583568568103294849163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH1)) = N3.frac (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082E0AtanDown ^ 2)) * q11EdgeS004G008082E0AtanH1)) = q11EdgeS004G008082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E0AtanDown ^ 2) 0 5 q11EdgeS004G008082E0AtanH1 q11EdgeS004G008082E0AtanH0 q11EdgeS004G008082E0AtanH1_exact hBridge33
theorem q11EdgeS004G008082E0AtanP0_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_085c2f37955542e7 : q11EdgeS004G008082E0AtanP1 = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanP1_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP1 = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_085c2f37955542e7
  have hBridge2 : q11EdgeS004G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge10 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (498380612428472919601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0AtanP0 * (q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498380612428472919601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (498380612428472919601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E0AtanP0 * (q11EdgeS004G008082E0AtanDown ^ 2)) = q11EdgeS004G008082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0AtanDown ^ 2) 0 q11EdgeS004G008082E0AtanP0 q11EdgeS004G008082E0AtanP1 q11EdgeS004G008082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de15cffae4592fbb : q11EdgeS004G008082E0AtanP2 = N3.frac (248383234844579735975935394455405009999201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanP2_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP2 = N3.frac (248383234844579735975935394455405009999201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de15cffae4592fbb
  have hBridge2 : q11EdgeS004G008082E0AtanP1 = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_085c2f37955542e7
  have hBridge3 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge10 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (498380612428472919601 : Int) * (498380612428472919601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (248383234844579735975935394455405009999201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0AtanP1 * (q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (248383234844579735975935394455405009999201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248383234844579735975935394455405009999201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (248383234844579735975935394455405009999201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E0AtanP1 * (q11EdgeS004G008082E0AtanDown ^ 2)) = q11EdgeS004G008082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0AtanDown ^ 2) 1 q11EdgeS004G008082E0AtanP1 q11EdgeS004G008082E0AtanP2 q11EdgeS004G008082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9246eb7b1dd2f6d9 : q11EdgeS004G008082E0AtanP3 = N3.frac (123789388698806863512283014104596929130528885920292251147238801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanP3_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP3 = N3.frac (123789388698806863512283014104596929130528885920292251147238801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9246eb7b1dd2f6d9
  have hBridge2 : q11EdgeS004G008082E0AtanP2 = N3.frac (248383234844579735975935394455405009999201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de15cffae4592fbb
  have hBridge3 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge10 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248383234844579735975935394455405009999201 : Int) * (498380612428472919601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (123789388698806863512283014104596929130528885920292251147238801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0AtanP2 * (q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (123789388698806863512283014104596929130528885920292251147238801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123789388698806863512283014104596929130528885920292251147238801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (123789388698806863512283014104596929130528885920292251147238801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E0AtanP2 * (q11EdgeS004G008082E0AtanDown ^ 2)) = q11EdgeS004G008082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0AtanDown ^ 2) 2 q11EdgeS004G008082E0AtanP2 q11EdgeS004G008082E0AtanP3 q11EdgeS004G008082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3581a2749ec93025 : q11EdgeS004G008082E0AtanP4 = N3.frac (61694231351857649098452889320979069931790523068490033517152058372760362794020638401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanP4_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP4 = N3.frac (61694231351857649098452889320979069931790523068490033517152058372760362794020638401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3581a2749ec93025
  have hBridge2 : q11EdgeS004G008082E0AtanP3 = N3.frac (123789388698806863512283014104596929130528885920292251147238801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9246eb7b1dd2f6d9
  have hBridge3 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge10 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123789388698806863512283014104596929130528885920292251147238801 : Int) * (498380612428472919601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (61694231351857649098452889320979069931790523068490033517152058372760362794020638401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0AtanP3 * (q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (61694231351857649098452889320979069931790523068490033517152058372760362794020638401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61694231351857649098452889320979069931790523068490033517152058372760362794020638401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (61694231351857649098452889320979069931790523068490033517152058372760362794020638401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E0AtanP3 * (q11EdgeS004G008082E0AtanDown ^ 2)) = q11EdgeS004G008082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0AtanDown ^ 2) 3 q11EdgeS004G008082E0AtanP3 q11EdgeS004G008082E0AtanP4 q11EdgeS004G008082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6990624fe5c012a : q11EdgeS004G008082E0AtanP5 = N3.frac (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanP5_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP5 = N3.frac (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6990624fe5c012a
  have hBridge2 : q11EdgeS004G008082E0AtanP4 = N3.frac (61694231351857649098452889320979069931790523068490033517152058372760362794020638401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3581a2749ec93025
  have hBridge3 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge10 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61694231351857649098452889320979069931790523068490033517152058372760362794020638401 : Int) * (498380612428472919601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0AtanP4 * (q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E0AtanP4 * (q11EdgeS004G008082E0AtanDown ^ 2)) = q11EdgeS004G008082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0AtanDown ^ 2) 4 q11EdgeS004G008082E0AtanP4 q11EdgeS004G008082E0AtanP5 q11EdgeS004G008082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a86da119ca5e69cf : q11EdgeS004G008082E0AtanP6 = N3.frac (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanP6_exact : (q11EdgeS004G008082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G008082E0AtanP6 = N3.frac (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a86da119ca5e69cf
  have hBridge2 : q11EdgeS004G008082E0AtanP5 = N3.frac (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6990624fe5c012a
  have hBridge3 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22324439801 : Int) * (22324439801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (498380612428472919601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E0AtanDown ^ 2) = (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanDown) := pow_two q11EdgeS004G008082E0AtanDown
  have hBridge10 : (q11EdgeS004G008082E0AtanDown ^ 2) = N3.frac (498380612428472919601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30747208804442709924438195257116088291310575656162018164877621296540522900269445522803078133126366198001 : Int) * (498380612428472919601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E0AtanP5 * (q11EdgeS004G008082E0AtanDown ^ 2)) = N3.frac (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E0AtanP5 * (q11EdgeS004G008082E0AtanDown ^ 2)) = q11EdgeS004G008082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E0AtanDown ^ 2) 5 q11EdgeS004G008082E0AtanP5 q11EdgeS004G008082E0AtanP6 q11EdgeS004G008082E0AtanP5_exact hBridge19
def q11EdgeS004G008082E0AtanSeries : QI := ⟨((765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519 : Rat) / (45045 * 2 ^ 507)), ((765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G008082E0AtanShifted : QI := ⟨((513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G008082E0AtanPositive : QI := ⟨((2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G008082E0AtanValue : QI := ⟨((176640946963 : Rat) / 137438953472), ((706563787853 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_008a75e7de566f3e : q11EdgeS004G008082E0AtanSeries.lo = N3.frac (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c4f7b5be160edba : q11EdgeS004G008082E0AtanSeries.hi = N3.frac (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanSeries_exact : atser q11EdgeS004G008082E0AtanRatio = q11EdgeS004G008082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082E0AtanRatio q11EdgeS004G008082E0AtanDown q11EdgeS004G008082E0AtanUp q11EdgeS004G008082E0AtanH0 q11EdgeS004G008082E0AtanP6 q11EdgeS004G008082E0AtanSeries
    q11EdgeS004G008082E0AtanDown_exact q11EdgeS004G008082E0AtanUp_exact q11EdgeS004G008082E0AtanH0_exact q11EdgeS004G008082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E0AtanDown = N3.frac (22324439801) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082E0AtanUp = N3.frac (44648879603) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082E0AtanH0 = N3.frac (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85bad45dafea2bd1
  have hBridge7 : q11EdgeS004G008082E0AtanP6 = N3.frac (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a86da119ca5e69cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22324439801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22324439801 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22324439801 : Int) * (8732990760115347474767566362510233182348069244167219467389149133057560057182883254404169604532009897921709255027144666997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (194959126506884306516645901727132243925802127669990661377284342461554838564521394860556852459768831743689353274878047739292717947597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanH0) = N3.frac (194959126506884306516645901727132243925802127669990661377284342461554838564521394860556852459768831743689353274878047739292717947597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22324439801 : Int) * (15323812754424292417101122089481385059165240199156661934210562036263609877633034072640907508200188568186226235341366519917601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) = N3.frac (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) / (13 : Rat)) = N3.frac (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((194959126506884306516645901727132243925802127669990661377284342461554838564521394860556852459768831743689353274878047739292717947597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanH0) - ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) / (13 : Rat))) = N3.frac (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((194959126506884306516645901727132243925802127669990661377284342461554838564521394860556852459768831743689353274878047739292717947597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (342095535357941112477594783016178516063435228137778150318391914636942937680167645523653800756824023547321791348245195558977351004837401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (765996145861983682051161981551330122460244341039123389887767257366020418276457228263100561940229472824719769129630203238026238535323960263661476030542436449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanH0) + ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) / (13 : Rat))) = N3.frac (765996145861983682051161981551330122460244341039123389887767257366020418276457228263100561940229472824719769129630203238026238535323960263661476030542436449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44648879603 : Int) * 549755813888 - (22324439801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G008082E0AtanUp - q11EdgeS004G008082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((765996145861983682051161981551330122460244341039123389887767257366020418276457228263100561940229472824719769129630203238026238535323960263661476030542436449 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanH0) + ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G008082E0AtanUp - q11EdgeS004G008082E0AtanDown)) = N3.frac (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082E0AtanSeries.lo = N3.frac (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_008a75e7de566f3e
  have hBridge52 : q11EdgeS004G008082E0AtanSeries.hi = N3.frac (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c4f7b5be160edba
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanH0) - ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) / (13 : Rat))) = q11EdgeS004G008082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanH0) + ((q11EdgeS004G008082E0AtanDown * q11EdgeS004G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G008082E0AtanUp - q11EdgeS004G008082E0AtanDown)) = q11EdgeS004G008082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23d50f059230da7f : q11EdgeS004G008082E0AtanShifted.lo = N3.frac (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d372643e92957fa4 : q11EdgeS004G008082E0AtanShifted.hi = N3.frac (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanShifted_exact : atanS q11EdgeS004G008082E0AtanReduced = q11EdgeS004G008082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082E0AtanReduced q11EdgeS004G008082E0AtanRatio q11EdgeS004G008082E0AtanIndex q11EdgeS004G008082E0AtanSeries q11EdgeS004G008082E0AtanShifted
    q11EdgeS004G008082E0AtanIndex_exact q11EdgeS004G008082E0AtanRatio_exact q11EdgeS004G008082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082E0AtanSeries.lo = N3.frac (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_008a75e7de566f3e
  have hBridge9 : q11EdgeS004G008082E0AtanSeries.hi = N3.frac (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c4f7b5be160edba
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (765996145861983679680439921520798212990512494737006273568161126371217836570001259829086003816667689345798929884839720055086224491984755039948433567019247519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082E0AtanSeries.lo) = N3.frac (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (765996145879149107276868020377329151661420265873406300451285766337022704073127744617487322482016483128979412176614383427523767994348063543016156305398618209 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082E0AtanSeries.hi) = N3.frac (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082E0AtanShifted.lo = N3.frac (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23d50f059230da7f
  have hBridge21 : q11EdgeS004G008082E0AtanShifted.hi = N3.frac (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d372643e92957fa4
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082E0AtanSeries.lo) = q11EdgeS004G008082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082E0AtanSeries.hi) = q11EdgeS004G008082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a41ded37d8cd7739 : q11EdgeS004G008082E0AtanPositive.lo = N3.frac (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b2981f4f5bbaeff : q11EdgeS004G008082E0AtanPositive.hi = N3.frac (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E0AtanPositive_exact : atanP q11EdgeS004G008082E0AtanMagnitude = q11EdgeS004G008082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082E0AtanMagnitude q11EdgeS004G008082E0AtanReduced q11EdgeS004G008082E0AtanShifted q11EdgeS004G008082E0AtanPositive
    q11EdgeS004G008082E0AtanReduced_exact q11EdgeS004G008082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E0AtanMagnitude = N3.frac (186896206672993984129) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (186896206672993984129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132025644054243984128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082E0AtanShifted.lo = N3.frac (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23d50f059230da7f
  have hBridge24 : q11EdgeS004G008082E0AtanShifted.hi = N3.frac (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d372643e92957fa4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (513994376877512843660555232717040630901462846572686159351283335983595248912520094296705333024132192883852266386764811659307340737884660998065976955680766888525629635068049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082E0AtanShifted.hi) = N3.frac (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (513994376875875820914070927514623499804832533806690998003045927149844391560802255163878599677072444567439530540547401220893135537869216241261326485272958678371828767752047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082E0AtanShifted.lo) = N3.frac (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082E0AtanPositive.lo = N3.frac (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a41ded37d8cd7739
  have hBridge46 : q11EdgeS004G008082E0AtanPositive.hi = N3.frac (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b2981f4f5bbaeff
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082E0AtanShifted.hi) = q11EdgeS004G008082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082E0AtanShifted.lo) = q11EdgeS004G008082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082E0AtanValue_exact : atanI q11EdgeS004G008082E0AtanArgument = q11EdgeS004G008082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082E0AtanArgument q11EdgeS004G008082E0AtanMagnitude q11EdgeS004G008082E0AtanPositive q11EdgeS004G008082E0AtanValue
    q11EdgeS004G008082E0AtanMagnitude_exact q11EdgeS004G008082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E0AtanArgument = N3.frac (186896206672993984129) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (186896206672993984129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186896206672993984129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082E0AtanPositive.lo = N3.frac (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a41ded37d8cd7739
  have hBridge10 : q11EdgeS004G008082E0AtanPositive.hi = N3.frac (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b2981f4f5bbaeff
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1413127575704 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1260946916522305596941736807813726009073942951814796371668205766288276073422650455436518857114572749801714405850866695880573854990258598633171714533930151962030907857043456 rfl
  have hInt13 : (2313321660532215785486535664239184766672930807471738469297127592565308212291667119156493635200951712326923713349301239904441342789914667054558995209677502660239619355672431 : Int) * 1099511627776 < ((1413127575704 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 538978375624687939859338996551498646829360770890402034609563516864682262259094726749966754565363196961733966787389449121991957035002723755587849983445848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G008082E0AtanPositive.lo) = N3.frac (1413127575704) 1099511627776 := root129_rdn_cert (1413127575704 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1413127575706 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1260947178963802593705372052815995578841855502750724959722809566875731001140948498121115200114021858805322850471381105560409535868912085791537032760373542237953751030693887 rfl
  have hInt17 : (2313321660533852808242019595902336865453566499259559753924881520012585061674773804705085160226420186554268877253918330076672789853121392536376474740211617482337218045575313 : Int) * 1099511627776 ≤ (1413127575706 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 538978113183190943095703751549229077061448219954473446554959716277227334540796684065370411565914087958125522166875039442156276156349236597222531757002457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G008082E0AtanPositive.hi) = N3.frac (1413127575706) 1099511627776 := root129_rup_cert (1413127575706 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082E0AtanValue.lo = N3.frac (176640946963) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G008082E0AtanValue.hi = N3.frac (706563787853) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1413127575704 : Int) * 137438953472 = (176640946963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082E0AtanPositive.lo) = q11EdgeS004G008082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1413127575706 : Int) * 549755813888 = (706563787853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082E0AtanPositive.hi) = q11EdgeS004G008082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082E0 : EV := ⟨⟨((241635214627 : Rat) / 549755813888), ((483270429273 : Rat) / 1099511627776)⟩, ⟨((1811298600429 : Rat) / 2199023255552), ((452824650111 : Rat) / 549755813888)⟩, ⟨((176640946963 : Rat) / 137438953472), ((706563787853 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G008082E0AtU_exact : edge q11EdgeS004G008082E0U q11EdgeS004G008082Y = q11EdgeS004G008082E0 := by
  refine q11Edge082_exact q11EdgeS004G008082E0U q11EdgeS004G008082Y q11EdgeS004G008082E0LogArgument q11EdgeS004G008082E0AtanArgument q11EdgeS004G008082E0LogValue q11EdgeS004G008082E0AtanValue q11EdgeS004G008082E0
    q11EdgeS004G008082E0LogArgument_exact q11EdgeS004G008082E0AtanArgument_exact q11EdgeS004G008082E0LogValue_exact q11EdgeS004G008082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E0U = N3.frac (186896206672993984129) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (186896206672993984129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186896206672993984129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082E0LogValue.lo = N3.frac (1811298600429) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G008082E0LogValue.hi = N3.frac (452824650111) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1811298600429 : Int) * (2199023255552 : Int) = (1811298600429 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) = N3.frac (1811298600429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (452824650111 : Int) * (549755813888 : Int) = (452824650111 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) = N3.frac (452824650111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082E0AtanValue.lo = N3.frac (176640946963) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G008082E0AtanValue.hi = N3.frac (706563787853) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1811298600429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-387724655123 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) - (1 : Rat)) = N3.frac (-387724655123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (186896206672993984129 : Int) * (-387724655123 : Int) * (187958926163630774578797608960000 : Int) = (-72464267276083523734270260542867 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) - (1 : Rat))) = N3.frac (-72464267276083523734270260542867) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8637818297960973096452096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (176640946963 : Int) * (8637818297960973096452096 : Int) = (7126755986300433190703125 : Int) * 17094764749675121 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.lo) = N3.frac (7126755986300433190703125) (8637818297960973096452096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8637818297960973096452096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-72464267276083523734270260542867 : Int) * 8637818297960973096452096 + (7126755986300433190703125 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (82613942985813902495429739457133 : Int) * 187958926163630774578797608960000 * 8637818297960973096452096 := rfl
  have hBridge57 : ((q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.lo)) = N3.frac (82613942985813902495429739457133) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((452824650111 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-96931163777 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) - (1 : Rat)) = N3.frac (-96931163777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (186896206672993984129 : Int) * (-96931163777 : Int) * (46989731540907693644699402240000 : Int) = (-18116066818320020158543837695233 : Int) * 85473823748375605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) - (1 : Rat))) = N3.frac (-18116066818320020158543837695233) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (706563787853 : Int) * (587371644261346170558742528 : Int) = (484619407069115339000546875 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.hi) = N3.frac (484619407069115339000546875) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18116066818320020158543837695233 : Int) * 587371644261346170558742528 + (484619407069115339000546875 : Int) * 46989731540907693644699402240000) * (46989731540907693644699402240000 : Int) = (20653485747209206961499912304767 : Int) * 46989731540907693644699402240000 * 587371644261346170558742528 := rfl
  have hBridge77 : ((q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.hi)) = N3.frac (20653485747209206961499912304767) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (483270429254 : Int) * 187958926163630774578797608960000 ≤ (82613942985813902495429739457133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107165735100869701863842888286208 rfl
  have hInt80 : (82613942985813902495429739457133 : Int) * 1099511627776 < ((483270429254 : Int)+1) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80793191062761072714954720673791 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.lo))) = N3.frac (483270429254) 1099511627776 := root129_rdn_cert (483270429254 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46989731540907693644699402240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((483270429273 : Int)-1) * 46989731540907693644699402240000 < (20653485747209206961499912304767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11911659251493172769017605128191 rfl
  have hInt84 : (20653485747209206961499912304767 : Int) * 1099511627776 ≤ (483270429273 : Int) * 46989731540907693644699402240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35078072289414520875681797111808 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.hi))) = N3.frac (483270429273) 1099511627776 := root129_rup_cert (483270429273 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082E0.g.lo = N3.frac (241635214627) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (483270429254 : Int) * 549755813888 = (241635214627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.lo))) = q11EdgeS004G008082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082E0.g.hi = N3.frac (483270429273) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (483270429273 : Int) * 1099511627776 = (483270429273 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E0AtanValue.hi))) = q11EdgeS004G008082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082E0.l.lo = N3.frac (1811298600429) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1811298600429 : Int) * 2199023255552 = (1811298600429 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.lo) = q11EdgeS004G008082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082E0.l.hi = N3.frac (452824650111) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (452824650111 : Int) * 549755813888 = (452824650111 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E0LogValue.hi) = q11EdgeS004G008082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082E0.a.lo = N3.frac (176640946963) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (176640946963 : Int) * 137438953472 = (176640946963 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G008082E0AtanValue.lo = q11EdgeS004G008082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082E0.a.hi = N3.frac (706563787853) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (706563787853 : Int) * 549755813888 = (706563787853 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G008082E0AtanValue.hi = q11EdgeS004G008082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082E0_exact : edge (q11EdgeS004G008082X) q11EdgeS004G008082Y = q11EdgeS004G008082E0 := by
  rw [q11EdgeS004G008082E0U_exact]
  exact q11EdgeS004G008082E0AtU_exact

end Li2Lean.P0.Q11Data
end
