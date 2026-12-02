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
def q11EdgeS004G008082F04U : Rat := ((571528413540684206629 : Rat) / 85473823748375605000)
def q11EdgeS004G008082F04LogArgument : Rat := ((329655506126429507247863873352031167543641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082F04AtanArgument : Rat := ((571528413540684206629 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082F04U_exact : q11EdgeS004G008082X + frequencyEdge 4 = q11EdgeS004G008082F04U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 2 + (9 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (571528413540684206629 : Int) * 85473823748375605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G008082X + frequencyEdge 4) = N3.frac (571528413540684206629) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082F04U = N3.frac (571528413540684206629) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (571528413540684206629 : Int) * 85473823748375605000 = (571528413540684206629 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X + frequencyEdge 4) = q11EdgeS004G008082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082F04LogArgument_exact : q11EdgeS004G008082F04U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082F04LogArgument := by
  have hBridge1 : q11EdgeS004G008082F04U = N3.frac (571528413540684206629) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571528413540684206629 : Int) * (571528413540684206629 : Int) * (7305774546168377558641876159116025000000 : Int) = (326644727484331342390012310852031167543641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082F04U * q11EdgeS004G008082F04U) = N3.frac (326644727484331342390012310852031167543641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04U ^ 2) = (q11EdgeS004G008082F04U * q11EdgeS004G008082F04U) := pow_two q11EdgeS004G008082F04U
  have hBridge8 : (q11EdgeS004G008082F04U ^ 2) = N3.frac (326644727484331342390012310852031167543641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((326644727484331342390012310852031167543641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (329655506126429507247863873352031167543641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082F04U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (329655506126429507247863873352031167543641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082F04LogArgument = N3.frac (329655506126429507247863873352031167543641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329655506126429507247863873352031167543641 : Int) * 7305774546168377558641876159116025000000 = (329655506126429507247863873352031167543641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082F04U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082F04AtanArgument_exact : q11EdgeS004G008082F04U / q11EdgeS004G008082Y = q11EdgeS004G008082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G008082F04U = N3.frac (571528413540684206629) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (571528413540684206629 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (571528413540684206629 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082F04U / q11EdgeS004G008082Y) = N3.frac (571528413540684206629) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082F04AtanArgument = N3.frac (571528413540684206629) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (571528413540684206629 : Int) * 54870562618750000000 = (571528413540684206629 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082F04U / q11EdgeS004G008082Y) = q11EdgeS004G008082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082F04LogK : Int := 6
def q11EdgeS004G008082F04LogDown : Rat := ((193800069905 : Rat) / 274877906944)
def q11EdgeS004G008082F04LogUp : Rat := ((775200279621 : Rat) / 1099511627776)
def q11EdgeS004G008082F04LogY : Rat := ((-81077837039 : Rat) / 468677976849)
theorem q11EdgeS004G008082F04LogK_exact : logRed q11EdgeS004G008082F04LogArgument = q11EdgeS004G008082F04LogK := by
  have hBridge1 : q11EdgeS004G008082F04LogArgument = N3.frac (329655506126429507247863873352031167543641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-391500914286031726009251390477939878039 : Int) * 329655506126429507247863873352031167543641 + (17665537203801252509035613287977444084590 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082F04LogArgument.num = (329655506126429507247863873352031167543641 : Int) ∧ q11EdgeS004G008082F04LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-391500914286031726009251390477939878039) (17665537203801252509035613287977444084590) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 329655506126429507247863873352031167543641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (329655506126429507247863873352031167543641 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 329655506126429507247863873352031167543641 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233784785477388081876540037091712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329655506126429507247863873352031167543641 : Int) * 1 * (233784785477388081876540037091712800000000 : Int) = (329655506126429507247863873352031167543641 : Int) * 7305774546168377558641876159116025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082F04LogArgument / pow2z (5 : Int)) = N3.frac (329655506126429507247863873352031167543641) (233784785477388081876540037091712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (233784785477388081876540037091712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233784785477388081876540037091712799999999 rfl
  have hInt41 : (4 : Int) * 233784785477388081876540037091712800000000 < (329655506126429507247863873352031167543641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53827376469736194237431471689242302630922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G008082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G008082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 329655506126429507247863873352031167543641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G008082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G008082F04LogDown_exact : rdn (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK) = q11EdgeS004G008082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogArgument = N3.frac (329655506126429507247863873352031167543641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (467569570954776163753080074183425600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329655506126429507247863873352031167543641 : Int) * 1 * (467569570954776163753080074183425600000000 : Int) = (329655506126429507247863873352031167543641 : Int) * 7305774546168377558641876159116025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK) = N3.frac (329655506126429507247863873352031167543641) (467569570954776163753080074183425600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (467569570954776163753080074183425600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (775200279620 : Int) * 467569570954776163753080074183425600000000 ≤ (329655506126429507247863873352031167543641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445735453117815144914230212328223427772416 rfl
  have hInt18 : (329655506126429507247863873352031167543641 : Int) * 1099511627776 < ((775200279620 : Int)+1) * 467569570954776163753080074183425600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21834117836961018838849861855202172227583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK)) = N3.frac (775200279620) 1099511627776 := root129_rdn_cert (775200279620 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F04LogDown = N3.frac (193800069905) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775200279620 : Int) * 274877906944 = (193800069905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK)) = q11EdgeS004G008082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F04LogUp_exact : rup (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK) = q11EdgeS004G008082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogArgument = N3.frac (329655506126429507247863873352031167543641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (467569570954776163753080074183425600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329655506126429507247863873352031167543641 : Int) * 1 * (467569570954776163753080074183425600000000 : Int) = (329655506126429507247863873352031167543641 : Int) * 7305774546168377558641876159116025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK) = N3.frac (329655506126429507247863873352031167543641) (467569570954776163753080074183425600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (467569570954776163753080074183425600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((775200279621 : Int)-1) * 467569570954776163753080074183425600000000 < (329655506126429507247863873352031167543641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445735453117815144914230212328223427772415 rfl
  have hInt18 : (329655506126429507247863873352031167543641 : Int) * 1099511627776 ≤ (775200279621 : Int) * 467569570954776163753080074183425600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21834117836961018838849861855202172227584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK)) = N3.frac (775200279621) 1099511627776 := root129_rup_cert (775200279621 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F04LogUp = N3.frac (775200279621) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775200279621 : Int) * 1099511627776 = (775200279621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082F04LogArgument / pow2z q11EdgeS004G008082F04LogK)) = q11EdgeS004G008082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F04LogY_exact : logCoordinate q11EdgeS004G008082F04LogDown = q11EdgeS004G008082F04LogY := by
  have hBridge1 : q11EdgeS004G008082F04LogDown = N3.frac (193800069905) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((193800069905 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81077837039 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082F04LogDown - (1 : Rat)) = N3.frac (-81077837039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((193800069905 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (468677976849 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082F04LogDown + (1 : Rat)) = N3.frac (468677976849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-81077837039 : Int) * 274877906944 * (468677976849 : Int) = (-81077837039 : Int) * 274877906944 * (468677976849 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082F04LogDown - (1 : Rat)) / (q11EdgeS004G008082F04LogDown + (1 : Rat))) = N3.frac (-81077837039) (468677976849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082F04LogDown = ((q11EdgeS004G008082F04LogDown - (1 : Rat)) / (q11EdgeS004G008082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082F04LogDown = N3.frac (-81077837039) (468677976849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt23 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-81077837039 : Int) * 468677976849 = (-81077837039 : Int) * 468677976849 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082F04LogDown = q11EdgeS004G008082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082F04LogH0 : Rat := ((198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692 : Rat) / 196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385)
def q11EdgeS004G008082F04LogH1 : Rat := ((304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467 : Rat) / 896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385)
def q11EdgeS004G008082F04LogH2 : Rat := ((833950658717633991588519736727785608805508259032865960787543253985192032 : Rat) / 4080449512330993910492381920503947069352162692312976448996554908907164385)
def q11EdgeS004G008082F04LogH3 : Rat := ((543407378166141084480243480871198872725463397111 : Rat) / 3715257429135645184608532730869023975385070075277)
def q11EdgeS004G008082F04LogH4 : Rat := ((275045782971810371360500 : Rat) / 2416249505815989579656811)
def q11EdgeS004G008082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F04LogP1 : Rat := ((6573615658922640287521 : Rat) / 219659045983271779968801)
def q11EdgeS004G008082F04LogP2 : Rat := ((43212422831232938246350600307792833548325441 : Rat) / 48250096482281106293617308193104207472533377601)
def q11EdgeS004G008082F04LogP3 : Rat := ((284061859383379056527045150543545145430412749679285457532319121761 : Rat) / 10598570161898685481798394598711550829486136863150588179211830932226401)
def q11EdgeS004G008082F04LogP4 : Rat := ((1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481 : Rat) / 2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201)
def q11EdgeS004G008082F04LogP5 : Rat := ((12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601 : Rat) / 511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001)
def q11EdgeS004G008082F04LogP6 : Rat := ((80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121 : Rat) / 112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801)
theorem q11EdgeS004G008082F04LogH6_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 6 0 = q11EdgeS004G008082F04LogH6 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082F04LogH5_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 5 1 = q11EdgeS004G008082F04LogH5 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6573615658922640287521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 219659045983271779968801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH6)) = q11EdgeS004G008082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 5 0 q11EdgeS004G008082F04LogH6 q11EdgeS004G008082F04LogH5 q11EdgeS004G008082F04LogH6_exact hBridge32
theorem q11EdgeS004G008082F04LogH4_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 4 2 = q11EdgeS004G008082F04LogH4 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH4 = N3.frac (275045782971810371360500) (2416249505815989579656811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2416249505815989579656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6573615658922640287521 : Int) * (1 : Int) * (2416249505815989579656811 : Int) = (6573615658922640287521 : Int) * 219659045983271779968801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH5) = N3.frac (6573615658922640287521) (2416249505815989579656811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2416249505815989579656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2416249505815989579656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2416249505815989579656811 + (6573615658922640287521 : Int) * 9) * (2416249505815989579656811 : Int) = (275045782971810371360500 : Int) * 9 * 2416249505815989579656811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH5)) = N3.frac (275045782971810371360500) (2416249505815989579656811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2416249505815989579656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2416249505815989579656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275045782971810371360500 : Int) * 2416249505815989579656811 = (275045782971810371360500 : Int) * 2416249505815989579656811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH5)) = q11EdgeS004G008082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 4 1 q11EdgeS004G008082F04LogH5 q11EdgeS004G008082F04LogH4 q11EdgeS004G008082F04LogH5_exact hBridge32
theorem q11EdgeS004G008082F04LogH3_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 3 3 = q11EdgeS004G008082F04LogH3 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH3 = N3.frac (543407378166141084480243480871198872725463397111) (3715257429135645184608532730869023975385070075277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F04LogH4 = N3.frac (275045782971810371360500) (2416249505815989579656811) := rfl
  have hInt19 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2416249505815989579656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (530751061305092169229790390124146282197867153611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6573615658922640287521 : Int) * (275045782971810371360500 : Int) * (530751061305092169229790390124146282197867153611 : Int) = (1808045265864130750064727249578941503942320500 : Int) * 219659045983271779968801 * 2416249505815989579656811 := rfl
  have hBridge23 : ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH4) = N3.frac (1808045265864130750064727249578941503942320500) (530751061305092169229790390124146282197867153611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (530751061305092169229790390124146282197867153611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3715257429135645184608532730869023975385070075277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 530751061305092169229790390124146282197867153611 + (1808045265864130750064727249578941503942320500 : Int) * 7) * (3715257429135645184608532730869023975385070075277 : Int) = (543407378166141084480243480871198872725463397111 : Int) * 7 * 530751061305092169229790390124146282197867153611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH4)) = N3.frac (543407378166141084480243480871198872725463397111) (3715257429135645184608532730869023975385070075277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3715257429135645184608532730869023975385070075277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3715257429135645184608532730869023975385070075277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (543407378166141084480243480871198872725463397111 : Int) * 3715257429135645184608532730869023975385070075277 = (543407378166141084480243480871198872725463397111 : Int) * 3715257429135645184608532730869023975385070075277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH4)) = q11EdgeS004G008082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 3 2 q11EdgeS004G008082F04LogH4 q11EdgeS004G008082F04LogH3 q11EdgeS004G008082F04LogH4_exact hBridge32
theorem q11EdgeS004G008082F04LogH2_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 2 4 = q11EdgeS004G008082F04LogH2 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH2 = N3.frac (833950658717633991588519736727785608805508259032865960787543253985192032) (4080449512330993910492381920503947069352162692312976448996554908907164385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F04LogH3 = N3.frac (543407378166141084480243480871198872725463397111) (3715257429135645184608532730869023975385070075277) := rfl
  have hInt19 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3715257429135645184608532730869023975385070075277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (816089902466198782098476384100789413870432538462595289799310981781432877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6573615658922640287521 : Int) * (543407378166141084480243480871198872725463397111 : Int) * (816089902466198782098476384100789413870432538462595289799310981781432877 : Int) = (3572151250287041898008670525399238987015144114054134197646454440751831 : Int) * 219659045983271779968801 * 3715257429135645184608532730869023975385070075277 := rfl
  have hBridge23 : ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH3) = N3.frac (3572151250287041898008670525399238987015144114054134197646454440751831) (816089902466198782098476384100789413870432538462595289799310981781432877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (816089902466198782098476384100789413870432538462595289799310981781432877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4080449512330993910492381920503947069352162692312976448996554908907164385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 816089902466198782098476384100789413870432538462595289799310981781432877 + (3572151250287041898008670525399238987015144114054134197646454440751831 : Int) * 5) * (4080449512330993910492381920503947069352162692312976448996554908907164385 : Int) = (833950658717633991588519736727785608805508259032865960787543253985192032 : Int) * 5 * 816089902466198782098476384100789413870432538462595289799310981781432877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH3)) = N3.frac (833950658717633991588519736727785608805508259032865960787543253985192032) (4080449512330993910492381920503947069352162692312976448996554908907164385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4080449512330993910492381920503947069352162692312976448996554908907164385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4080449512330993910492381920503947069352162692312976448996554908907164385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (833950658717633991588519736727785608805508259032865960787543253985192032 : Int) * 4080449512330993910492381920503947069352162692312976448996554908907164385 = (833950658717633991588519736727785608805508259032865960787543253985192032 : Int) * 4080449512330993910492381920503947069352162692312976448996554908907164385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH3)) = q11EdgeS004G008082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 2 3 q11EdgeS004G008082F04LogH3 q11EdgeS004G008082F04LogH2 q11EdgeS004G008082F04LogH3_exact hBridge32
theorem q11EdgeS004G008082F04LogH1_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 1 5 = q11EdgeS004G008082F04LogH1 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH1 = N3.frac (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467) (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F04LogH2 = N3.frac (833950658717633991588519736727785608805508259032865960787543253985192032) (4080449512330993910492381920503947069352162692312976448996554908907164385) := rfl
  have hInt19 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4080449512330993910492381920503947069352162692312976448996554908907164385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6573615658922640287521 : Int) * (833950658717633991588519736727785608805508259032865960787543253985192032 : Int) * (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) = (5482071108915089483356898805547883907128259106044727785930831941199002061144158561480878232672 : Int) * 219659045983271779968801 * 4080449512330993910492381920503947069352162692312976448996554908907164385 := rfl
  have hBridge23 : ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH2) = N3.frac (5482071108915089483356898805547883907128259106044727785930831941199002061144158561480878232672) (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 + (5482071108915089483356898805547883907128259106044727785930831941199002061144158561480878232672 : Int) * 3) * (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) = (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467 : Int) * 3 * 896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH2)) = N3.frac (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467) (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467 : Int) * 896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 = (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467 : Int) * 896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH2)) = q11EdgeS004G008082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 1 4 q11EdgeS004G008082F04LogH2 q11EdgeS004G008082F04LogH1 q11EdgeS004G008082F04LogH2_exact hBridge32
theorem q11EdgeS004G008082F04LogH0_exact : hsum (q11EdgeS004G008082F04LogY ^ 2) 0 6 = q11EdgeS004G008082F04LogH0 := by
  have hBridge1 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt2 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge6 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge8 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F04LogH0 = N3.frac (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692) (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F04LogH1 = N3.frac (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467) (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385) := rfl
  have hInt19 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6573615658922640287521 : Int) * (304251286796092656597388392017865650702037437122037747985107167223218645189062221224334437683467 : Int) * (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) = (2000031023130157835355590495258455000744343414500095373508741291832969082365194065760829241379442753152421850068115307 : Int) * 219659045983271779968801 * 896307647061532701342094479636953300384727534047979060597529005846058929383754187988560678352385 := rfl
  have hBridge23 : ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH1) = N3.frac (2000031023130157835355590495258455000744343414500095373508741291832969082365194065760829241379442753152421850068115307) (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 + (2000031023130157835355590495258455000744343414500095373508741291832969082365194065760829241379442753152421850068115307 : Int) * 1) * (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) = (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692 : Int) * 1 * 196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH1)) = N3.frac (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692) (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692 : Int) * 196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 = (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692 : Int) * 196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F04LogY ^ 2) * q11EdgeS004G008082F04LogH1)) = q11EdgeS004G008082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 0 5 q11EdgeS004G008082F04LogH1 q11EdgeS004G008082F04LogH0 q11EdgeS004G008082F04LogH1_exact hBridge32
theorem q11EdgeS004G008082F04LogP0_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F04LogP0 := by
  have hBridge1 : q11EdgeS004G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082F04LogP1_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F04LogP1 := by
  have hBridge1 : q11EdgeS004G008082F04LogP1 = N3.frac (6573615658922640287521) (219659045983271779968801) := rfl
  have hBridge2 : q11EdgeS004G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt4 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge8 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge10 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6573615658922640287521 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 1 * 219659045983271779968801 := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogP0 * (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6573615658922640287521 : Int) * 219659045983271779968801 = (6573615658922640287521 : Int) * 219659045983271779968801 := rfl
  have hBridge19 : (q11EdgeS004G008082F04LogP0 * (q11EdgeS004G008082F04LogY ^ 2)) = q11EdgeS004G008082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 0 q11EdgeS004G008082F04LogP0 q11EdgeS004G008082F04LogP1 q11EdgeS004G008082F04LogP0_exact hBridge19
theorem q11EdgeS004G008082F04LogP2_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F04LogP2 := by
  have hBridge1 : q11EdgeS004G008082F04LogP2 = N3.frac (43212422831232938246350600307792833548325441) (48250096482281106293617308193104207472533377601) := rfl
  have hBridge2 : q11EdgeS004G008082F04LogP1 = N3.frac (6573615658922640287521) (219659045983271779968801) := rfl
  have hBridge3 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt4 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge8 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge10 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge9.trans hBridge8
  have hInt11 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48250096482281106293617308193104207472533377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6573615658922640287521 : Int) * (6573615658922640287521 : Int) * (48250096482281106293617308193104207472533377601 : Int) = (43212422831232938246350600307792833548325441 : Int) * 219659045983271779968801 * 219659045983271779968801 := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogP1 * (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (43212422831232938246350600307792833548325441) (48250096482281106293617308193104207472533377601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48250096482281106293617308193104207472533377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48250096482281106293617308193104207472533377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43212422831232938246350600307792833548325441 : Int) * 48250096482281106293617308193104207472533377601 = (43212422831232938246350600307792833548325441 : Int) * 48250096482281106293617308193104207472533377601 := rfl
  have hBridge19 : (q11EdgeS004G008082F04LogP1 * (q11EdgeS004G008082F04LogY ^ 2)) = q11EdgeS004G008082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 1 q11EdgeS004G008082F04LogP1 q11EdgeS004G008082F04LogP2 q11EdgeS004G008082F04LogP1_exact hBridge19
theorem q11EdgeS004G008082F04LogP3_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F04LogP3 := by
  have hBridge1 : q11EdgeS004G008082F04LogP3 = N3.frac (284061859383379056527045150543545145430412749679285457532319121761) (10598570161898685481798394598711550829486136863150588179211830932226401) := rfl
  have hBridge2 : q11EdgeS004G008082F04LogP2 = N3.frac (43212422831232938246350600307792833548325441) (48250096482281106293617308193104207472533377601) := rfl
  have hBridge3 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt4 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge8 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge10 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge9.trans hBridge8
  have hInt11 : (48250096482281106293617308193104207472533377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10598570161898685481798394598711550829486136863150588179211830932226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43212422831232938246350600307792833548325441 : Int) * (6573615658922640287521 : Int) * (10598570161898685481798394598711550829486136863150588179211830932226401 : Int) = (284061859383379056527045150543545145430412749679285457532319121761 : Int) * 48250096482281106293617308193104207472533377601 * 219659045983271779968801 := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogP2 * (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (284061859383379056527045150543545145430412749679285457532319121761) (10598570161898685481798394598711550829486136863150588179211830932226401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10598570161898685481798394598711550829486136863150588179211830932226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10598570161898685481798394598711550829486136863150588179211830932226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284061859383379056527045150543545145430412749679285457532319121761 : Int) * 10598570161898685481798394598711550829486136863150588179211830932226401 = (284061859383379056527045150543545145430412749679285457532319121761 : Int) * 10598570161898685481798394598711550829486136863150588179211830932226401 := rfl
  have hBridge19 : (q11EdgeS004G008082F04LogP2 * (q11EdgeS004G008082F04LogY ^ 2)) = q11EdgeS004G008082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 2 q11EdgeS004G008082F04LogP2 q11EdgeS004G008082F04LogP3 q11EdgeS004G008082F04LogP2_exact hBridge19
theorem q11EdgeS004G008082F04LogP4_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F04LogP4 := by
  have hBridge1 : q11EdgeS004G008082F04LogP4 = N3.frac (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481) (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201) := rfl
  have hBridge2 : q11EdgeS004G008082F04LogP3 = N3.frac (284061859383379056527045150543545145430412749679285457532319121761) (10598570161898685481798394598711550829486136863150588179211830932226401) := rfl
  have hBridge3 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt4 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge8 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge10 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge9.trans hBridge8
  have hInt11 : (10598570161898685481798394598711550829486136863150588179211830932226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284061859383379056527045150543545145430412749679285457532319121761 : Int) * (6573615658922640287521 : Int) * (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 : Int) = (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481 : Int) * 10598570161898685481798394598711550829486136863150588179211830932226401 * 219659045983271779968801 := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogP3 * (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481) (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481 : Int) * 2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 = (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481 : Int) * 2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 := rfl
  have hBridge19 : (q11EdgeS004G008082F04LogP3 * (q11EdgeS004G008082F04LogY ^ 2)) = q11EdgeS004G008082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 3 q11EdgeS004G008082F04LogP3 q11EdgeS004G008082F04LogP4 q11EdgeS004G008082F04LogP3_exact hBridge19
theorem q11EdgeS004G008082F04LogP5_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F04LogP5 := by
  have hBridge1 : q11EdgeS004G008082F04LogP5 = N3.frac (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601) (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001) := rfl
  have hBridge2 : q11EdgeS004G008082F04LogP4 = N3.frac (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481) (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201) := rfl
  have hBridge3 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt4 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge8 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge10 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge9.trans hBridge8
  have hInt11 : (2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1867313486945261706550681826568658228241293623105145140547947154936371083389495247844481 : Int) * (6573615658922640287521 : Int) * (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 : Int) = (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601 : Int) * 2328071810549435587901544102953125455544746841683062495058516898301451764633127761009248515201 * 219659045983271779968801 := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogP4 * (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601) (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601 : Int) * 511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 = (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601 : Int) * 511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 := rfl
  have hBridge19 : (q11EdgeS004G008082F04LogP4 * (q11EdgeS004G008082F04LogY ^ 2)) = q11EdgeS004G008082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 4 q11EdgeS004G008082F04LogP4 q11EdgeS004G008082F04LogP5 q11EdgeS004G008082F04LogP4_exact hBridge19
theorem q11EdgeS004G008082F04LogP6_exact : (q11EdgeS004G008082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F04LogP6 := by
  have hBridge1 : q11EdgeS004G008082F04LogP6 = N3.frac (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121) (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801) := rfl
  have hBridge2 : q11EdgeS004G008082F04LogP5 = N3.frac (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601) (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001) := rfl
  have hBridge3 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hInt4 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge8 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge10 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge9.trans hBridge8
  have hInt11 : (511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12275001177900809595576380566628284350841401847571262266855311038735874865984417024785905213185793105333021601 : Int) * (6573615658922640287521 : Int) * (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 : Int) = (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121 : Int) * 511382032885837259581599527774031111282431694779627235923413539651018264702494403831129351946909074033316783354244001 * 219659045983271779968801 := rfl
  have hBridge15 : (q11EdgeS004G008082F04LogP5 * (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121) (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121 : Int) * 112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 = (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121 : Int) * 112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 := rfl
  have hBridge19 : (q11EdgeS004G008082F04LogP5 * (q11EdgeS004G008082F04LogY ^ 2)) = q11EdgeS004G008082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04LogY ^ 2) 5 q11EdgeS004G008082F04LogP5 q11EdgeS004G008082F04LogP6 q11EdgeS004G008082F04LogP5_exact hBridge19
def q11EdgeS004G008082F04LogPositive : QI := ⟨((523557629243 : Rat) / 137438953472), ((2094230517255 : Rat) / 549755813888)⟩
theorem q11EdgeS004G008082F04LogPositive_exact : logPos q11EdgeS004G008082F04LogArgument q11EdgeS004G008082F04LogK = q11EdgeS004G008082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082F04LogArgument q11EdgeS004G008082F04LogK q11EdgeS004G008082F04LogDown q11EdgeS004G008082F04LogUp q11EdgeS004G008082F04LogY q11EdgeS004G008082F04LogH0 q11EdgeS004G008082F04LogP6 q11EdgeS004G008082F04LogPositive
    q11EdgeS004G008082F04LogDown_exact q11EdgeS004G008082F04LogUp_exact q11EdgeS004G008082F04LogY_exact q11EdgeS004G008082F04LogH0_exact q11EdgeS004G008082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04LogDown = N3.frac (193800069905) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G008082F04LogUp = N3.frac (775200279621) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082F04LogY = N3.frac (-81077837039) (468677976849) := rfl
  have hBridge7 : q11EdgeS004G008082F04LogH0 = N3.frac (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692) (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385) := rfl
  have hBridge8 : q11EdgeS004G008082F04LogP6 = N3.frac (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121) (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (193800069905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193800069904 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (468677976849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468677976848 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-81077837039 : Int) * 1 < (0 : Int) * 468677976849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81077837038 rfl
  have hBridge16 : q11EdgeS004G008082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082F04LogY) = N3.frac (81077837039) (468677976849) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-81077837039) (468677976849))
  have hInt18 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-81077837039 : Int) * (198882113684177502774271408688260432844480545904656581204022954057475000992825539540745629740939436255979383441452055692 : Int) * (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) = (-16124931603257615482682347675583748126556396931463505122118643480287341970312672303041825068687319399530824740009744768927528375988 : Int) * 468677976849 * 196882082661047344938915818193001977843736202490156485830514212765642031910460345474984800499559993502826961591383940385 := rfl
  have hBridge22 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0) = N3.frac (-16124931603257615482682347675583748126556396931463505122118643480287341970312672303041825068687319399530824740009744768927528375988) (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16124931603257615482682347675583748126556396931463505122118643480287341970312672303041825068687319399530824740009744768927528375988 : Int) * (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) = (-32249863206515230965364695351167496253112793862927010244237286960574683940625344606083650137374638799061649480019489537855056751976 : Int) * 1 * 92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) = N3.frac (-32249863206515230965364695351167496253112793862927010244237286960574683940625344606083650137374638799061649480019489537855056751976) (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52646451604011066144580864907512659149108964450928139193671458441019726022785085972031864520260381017645896696651183364664470820682308392534023650244049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81077837039 : Int) * (80691139956342616144456559464235869770077841830855834747138497098122673950648968092863740473555992589727587051882706946402343741121 : Int) * (52646451604011066144580864907512659149108964450928139193671458441019726022785085972031864520260381017645896696651183364664470820682308392534023650244049 : Int) = (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * 468677976849 * 112329689476689128184832382818410835964432356252057102712406904817277489977289858786350938774747192297949008885564690628475464093722721412801 := rfl
  have hBridge32 : ((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) = N3.frac (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719) (52646451604011066144580864907512659149108964450928139193671458441019726022785085972031864520260381017645896696651183364664470820682308392534023650244049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (468677976849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-81077837039 : Int) * (-81077837039 : Int) * (219659045983271779968801 : Int) = (6573615658922640287521 : Int) * 468677976849 * 468677976849 := rfl
  have hBridge37 : (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) = N3.frac (6573615658922640287521) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082F04LogY ^ 2) = (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogY) := pow_two q11EdgeS004G008082F04LogY
  have hBridge39 : (q11EdgeS004G008082F04LogY ^ 2) = N3.frac (6573615658922640287521) (219659045983271779968801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 219659045983271779968801 - (6573615658922640287521 : Int) * 1) * (219659045983271779968801 : Int) = (213085430324349139681280 : Int) * 1 * 219659045983271779968801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2)) = N3.frac (213085430324349139681280) (219659045983271779968801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (52646451604011066144580864907512659149108964450928139193671458441019726022785085972031864520260381017645896696651183364664470820682308392534023650244049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (219659045983271779968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (51070930153930673066942741258746673100971916877567172874616420611184237539857354924908776193455428256039128282068267382362902435465114149292073518366720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (213085430324349139681280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * 219659045983271779968801 * (51070930153930673066942741258746673100971916877567172874616420611184237539857354924908776193455428256039128282068267382362902435465114149292073518366720 : Int) = (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * 52646451604011066144580864907512659149108964450928139193671458441019726022785085972031864520260381017645896696651183364664470820682308392534023650244049 * (213085430324349139681280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))) = N3.frac (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719) (51070930153930673066942741258746673100971916877567172874616420611184237539857354924908776193455428256039128282068267382362902435465114149292073518366720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (51070930153930673066942741258746673100971916877567172874616420611184237539857354924908776193455428256039128282068267382362902435465114149292073518366720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * (25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 : Int) = (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * 1 * 51070930153930673066942741258746673100971916877567172874616420611184237539857354924908776193455428256039128282068267382362902435465114149292073518366720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2)))) = N3.frac (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719) (25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G008082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G008082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((775200279621 : Int) * 274877906944 - (193800069905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G008082F04LogUp - q11EdgeS004G008082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (775200279620 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (193800069905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (775200279620 : Int) = (1 : Int) * 1099511627776 * (193800069905 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082F04LogUp - q11EdgeS004G008082F04LogDown) / q11EdgeS004G008082F04LogDown) = N3.frac (1) (775200279620) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1966230810926330913077295538461746914387418799786336155672732193530593145284508164608987883448033987857506438859628294220971743765406894747744830457118720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32249863206515230965364695351167496253112793862927010244237286960574683940625344606083650137374638799061649480019489537855056751976 : Int) * 25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 - (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * 92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865) * (1966230810926330913077295538461746914387418799786336155672732193530593145284508164608987883448033987857506438859628294220971743765406894747744830457118720 : Int) = (-687197598429923476149727829384200939817113355047454984004960032360362965740397327070406199488436690294926047760596843840751480323548665687055314435936291 : Int) * 92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 * 25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) = N3.frac (-687197598429923476149727829384200939817113355047454984004960032360362965740397327070406199488436690294926047760596843840751480323548665687055314435936291) (1966230810926330913077295538461746914387418799786336155672732193530593145284508164608987883448033987857506438859628294220971743765406894747744830457118720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1966230810926330913077295538461746914387418799786336155672732193530593145284508164608987883448033987857506438859628294220971743765406894747744830457118720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (187514382450707522685746721121000949324361686686166396682046145775851549652529541455172336907199286256552356611216382429215597511807145571493609472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-687197598429923476149727829384200939817113355047454984004960032360362965740397327070406199488436690294926047760596843840751480323548665687055314435936291 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1966230810926330913077295538461746914387418799786336155672732193530593145284508164608987883448033987857506438859628294220971743765406894747744830457118720) * (187514382450707522685746721121000949324361686686166396682046145775851549652529541455172336907199286256552356611216382429215597511807145571493609472000000000000000000000 : Int) = (714314123069015846594303745534652502174380326979436439720587590956398027031413659209728934982343564640966689761256117531209548282958714904164348139975567500963104565069 : Int) * 1966230810926330913077295538461746914387418799786336155672732193530593145284508164608987883448033987857506438859628294220971743765406894747744830457118720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogK : Rat) * L2.lo)) = N3.frac (714314123069015846594303745534652502174380326979436439720587590956398027031413659209728934982343564640966689761256117531209548282958714904164348139975567500963104565069) (187514382450707522685746721121000949324361686686166396682046145775851549652529541455172336907199286256552356611216382429215597511807145571493609472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (131082054061755394205153035897449794292494586652422410378182146235372876352300544307265858896535599190500429257308552948064782917693792983182988697141248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32249863206515230965364695351167496253112793862927010244237286960574683940625344606083650137374638799061649480019489537855056751976 : Int) * 25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 + (6542263095871488206211179411455928997876797658306946771530808839284964551401647363326716968946961456031824888395232551942602533170270041180719 : Int) * 92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865) * (131082054061755394205153035897449794292494586652422410378182146235372876352300544307265858896535599190500429257308552948064782917693792983182988697141248 : Int) = (-45813173161494330625701243041845287363526685958295209641712681969641226966034185743636833702408151805139598902113054068525711154959191705255581872940371 : Int) * 92274296179397251845374105158219673985657806850344737616460936748341036494352053037457468237159662269604525120779654609631426146865 * 25535465076965336533471370629373336550485958438783586437308210305592118769928677462454388096727714128019564141034133691181451217732557074646036759183360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) = N3.frac (-45813173161494330625701243041845287363526685958295209641712681969641226966034185743636833702408151805139598902113054068525711154959191705255581872940371) (131082054061755394205153035897449794292494586652422410378182146235372876352300544307265858896535599190500429257308552948064782917693792983182988697141248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (131082054061755394205153035897449794292494586652422410378182146235372876352300544307265858896535599190500429257308552948064782917693792983182988697141248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775200279620 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (655410270308776971025765179487248971462472933262112051890910731176864381761502721536329294482677995952502146286542764740323914588468964915914943485706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45813173161494330625701243041845287363526685958295209641712681969641226966034185743636833702408151805139598902113054068525711154959191705255581872940371 : Int) * 775200279620 + (1 : Int) * 131082054061755394205153035897449794292494586652422410378182146235372876352300544307265858896535599190500429257308552948064782917693792983182988697141248) * (655410270308776971025765179487248971462472933262112051890910731176864381761502721536329294482677995952502146286542764740323914588468964915914943485706240 : Int) = (-229065865806626180948555433458467700965815150526724726067828870297510879972366876805655134791493906142349600864958109659434189766112134266193377166457503 : Int) * 131082054061755394205153035897449794292494586652422410378182146235372876352300544307265858896535599190500429257308552948064782917693792983182988697141248 * 775200279620 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogUp - q11EdgeS004G008082F04LogDown) / q11EdgeS004G008082F04LogDown)) = N3.frac (-229065865806626180948555433458467700965815150526724726067828870297510879972366876805655134791493906142349600864958109659434189766112134266193377166457503) (655410270308776971025765179487248971462472933262112051890910731176864381761502721536329294482677995952502146286542764740323914588468964915914943485706240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (655410270308776971025765179487248971462472933262112051890910731176864381761502721536329294482677995952502146286542764740323914588468964915914943485706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (62504794150235840895248907040333649774787228895388798894015381925283849884176513818390778969066428752184118870405460809738532503935715190497869824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-229065865806626180948555433458467700965815150526724726067828870297510879972366876805655134791493906142349600864958109659434189766112134266193377166457503 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 655410270308776971025765179487248971462472933262112051890910731176864381761502721536329294482677995952502146286542764740323914588468964915914943485706240) * (62504794150235840895248907040333649774787228895388798894015381925283849884176513818390778969066428752184118870405460809738532503935715190497869824000000000000000000000 : Int) = (238104707721780412575421185704924063479047200969885086360052314504417054452331834825186145504828163058763950643456766311443639839868138855212255113963649433370760355217 : Int) * 655410270308776971025765179487248971462472933262112051890910731176864381761502721536329294482677995952502146286542764740323914588468964915914943485706240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogUp - q11EdgeS004G008082F04LogDown) / q11EdgeS004G008082F04LogDown)) + ((q11EdgeS004G008082F04LogK : Rat) * L2.hi)) = N3.frac (238104707721780412575421185704924063479047200969885086360052314504417054452331834825186145504828163058763950643456766311443639839868138855212255113963649433370760355217) (62504794150235840895248907040333649774787228895388798894015381925283849884176513818390778969066428752184118870405460809738532503935715190497869824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (187514382450707522685746721121000949324361686686166396682046145775851549652529541455172336907199286256552356611216382429215597511807145571493609472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4188461033944 : Int) * 187514382450707522685746721121000949324361686686166396682046145775851549652529541455172336907199286256552356611216382429215597511807145571493609472000000000000000000000 ≤ (714314123069015846594303745534652502174380326979436439720587590956398027031413659209728934982343564640966689761256117531209548282958714904164348139975567500963104565069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138527196560069804004005140942794275911004227801513993812321618375944385754258509128808886289449257007933428194504967554091777377409962928822202285307548057512699756544 rfl
  have hInt115 : (714314123069015846594303745534652502174380326979436439720587590956398027031413659209728934982343564640966689761256117531209548282958714904164348139975567500963104565069 : Int) * 1099511627776 < ((4188461033944 : Int)+1) * 187514382450707522685746721121000949324361686686166396682046145775851549652529541455172336907199286256552356611216382429215597511807145571493609472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48987185890637718681741580178206673413357458884652402869724527399907163898271032326363450617750029248618928416711414875123820134397182642671407186692451942487300243455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogK : Rat) * L2.lo))) = N3.frac (4188461033944) 1099511627776 := root129_rdn_cert (4188461033944 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (62504794150235840895248907040333649774787228895388798894015381925283849884176513818390778969066428752184118870405460809738532503935715190497869824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4188461034510 : Int)-1) * 62504794150235840895248907040333649774787228895388798894015381925283849884176513818390778969066428752184118870405460809738532503935715190497869824000000000000000000000 < (238104707721780412575421185704924063479047200969885086360052314504417054452331834825186145504828163058763950643456766311443639839868138855212255113963649433370760355217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34596237190442378009586930090530003393411304008833513534756253510383010207007415814464150594265997356586843136325143581593573068525952546098819362904772687451643707391 rfl
  have hInt119 : (238104707721780412575421185704924063479047200969885086360052314504417054452331834825186145504828163058763950643456766311443639839868138855212255113963649433370760355217 : Int) * 1099511627776 ≤ (4188461034510 : Int) * 62504794150235840895248907040333649774787228895388798894015381925283849884176513818390778969066428752184118870405460809738532503935715190497869824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27908556959793462885661976949803646381375924886555285359259128414900839677169098003926628374800431395597275734080317228144959435409762644399050461095227312548356292608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogUp - q11EdgeS004G008082F04LogDown) / q11EdgeS004G008082F04LogDown)) + ((q11EdgeS004G008082F04LogK : Rat) * L2.hi))) = N3.frac (4188461034510) 1099511627776 := root129_rup_cert (4188461034510 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082F04LogPositive.lo = N3.frac (523557629243) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G008082F04LogPositive.hi = N3.frac (2094230517255) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4188461033944 : Int) * 137438953472 = (523557629243 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogK : Rat) * L2.lo))) = q11EdgeS004G008082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4188461034510 : Int) * 549755813888 = (2094230517255 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082F04LogY * q11EdgeS004G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082F04LogY) * q11EdgeS004G008082F04LogP6) / ((1 : Rat) - (q11EdgeS004G008082F04LogY ^ 2))))) + ((q11EdgeS004G008082F04LogUp - q11EdgeS004G008082F04LogDown) / q11EdgeS004G008082F04LogDown)) + ((q11EdgeS004G008082F04LogK : Rat) * L2.hi))) = q11EdgeS004G008082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082F04LogValue : QI := ⟨((523557629243 : Rat) / 137438953472), ((2094230517255 : Rat) / 549755813888)⟩
theorem q11EdgeS004G008082F04LogValue_exact : logI q11EdgeS004G008082F04LogArgument = q11EdgeS004G008082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082F04LogArgument q11EdgeS004G008082F04LogK q11EdgeS004G008082F04LogPositive q11EdgeS004G008082F04LogValue q11EdgeS004G008082F04LogK_exact q11EdgeS004G008082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04LogArgument = N3.frac (329655506126429507247863873352031167543641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (329655506126429507247863873352031167543641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329655506126429507247863873352031167543640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F04LogPositive.lo = N3.frac (523557629243) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G008082F04LogPositive.hi = N3.frac (2094230517255) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G008082F04LogValue.lo = N3.frac (523557629243) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G008082F04LogValue.hi = N3.frac (2094230517255) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (523557629243 : Int) * 137438953472 = (523557629243 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G008082F04LogPositive.lo = q11EdgeS004G008082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2094230517255 : Int) * 549755813888 = (2094230517255 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G008082F04LogPositive.hi = q11EdgeS004G008082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082F04AtanMagnitude : Rat := ((571528413540684206629 : Rat) / 54870562618750000000)
def q11EdgeS004G008082F04AtanReduced : Rat := ((54870562618750000000 : Rat) / 571528413540684206629)
def q11EdgeS004G008082F04AtanRatio : Rat := ((54870562618750000000 : Rat) / 571528413540684206629)
def q11EdgeS004G008082F04AtanDown : Rat := ((52780246959 : Rat) / 549755813888)
def q11EdgeS004G008082F04AtanUp : Rat := ((105560493919 : Rat) / 1099511627776)
def q11EdgeS004G008082F04AtanIndex : Nat := 0
theorem q11EdgeS004G008082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082F04AtanArgument = q11EdgeS004G008082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082F04AtanArgument = N3.frac (571528413540684206629) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (571528413540684206629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571528413540684206629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082F04AtanMagnitude = N3.frac (571528413540684206629) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (571528413540684206629 : Int) * 54870562618750000000 = (571528413540684206629 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082F04AtanArgument = q11EdgeS004G008082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082F04AtanMagnitude = q11EdgeS004G008082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G008082F04AtanMagnitude = N3.frac (571528413540684206629) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (571528413540684206629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516657850921934206628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (571528413540684206629 : Int) = (54870562618750000000 : Int) * 1 * (571528413540684206629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082F04AtanMagnitude) = N3.frac (54870562618750000000) (571528413540684206629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082F04AtanReduced = N3.frac (54870562618750000000) (571528413540684206629) := rfl
  have hInt14 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 571528413540684206629 = (54870562618750000000 : Int) * 571528413540684206629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082F04AtanMagnitude) = q11EdgeS004G008082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082F04AtanIndex_exact : atIdx q11EdgeS004G008082F04AtanReduced = q11EdgeS004G008082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G008082F04AtanReduced = N3.frac (54870562618750000000) (571528413540684206629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (571528413540684206629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571528413540684206628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54870562618750000000 : Int) * 8 < (1 : Int) * 571528413540684206629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132563912590684206628 rfl
  have hBridge13 : q11EdgeS004G008082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G008082F04AtanIndex]
theorem q11EdgeS004G008082F04AtanRatio_exact : (q11EdgeS004G008082F04AtanReduced - (q11EdgeS004G008082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082F04AtanReduced * ((q11EdgeS004G008082F04AtanIndex : Rat) / 4)) = q11EdgeS004G008082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G008082F04AtanReduced = N3.frac (54870562618750000000) (571528413540684206629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G008082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G008082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G008082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 1 - (0 : Int) * 571528413540684206629) * (571528413540684206629 : Int) = (54870562618750000000 : Int) * 571528413540684206629 * 1 := rfl
  have hBridge16 : (q11EdgeS004G008082F04AtanReduced - ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (54870562618750000000) (571528413540684206629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 571528413540684206629 * 1 := rfl
  have hBridge22 : (q11EdgeS004G008082F04AtanReduced * ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082F04AtanReduced * ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54870562618750000000 : Int) * 1 * (571528413540684206629 : Int) = (54870562618750000000 : Int) * 571528413540684206629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F04AtanReduced - ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F04AtanReduced * ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54870562618750000000) (571528413540684206629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082F04AtanRatio = N3.frac (54870562618750000000) (571528413540684206629) := rfl
  have hInt35 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (571528413540684206629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54870562618750000000 : Int) * 571528413540684206629 = (54870562618750000000 : Int) * 571528413540684206629 := rfl
  have hBridge38 : ((q11EdgeS004G008082F04AtanReduced - ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F04AtanReduced * ((q11EdgeS004G008082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082F04AtanDown_exact : rdn q11EdgeS004G008082F04AtanRatio = q11EdgeS004G008082F04AtanDown := by
  have hBridge1 : q11EdgeS004G008082F04AtanRatio = N3.frac (54870562618750000000) (571528413540684206629) := rfl
  have hInt2 : 0 < (571528413540684206629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105560493918 : Int) * 571528413540684206629 ≤ (54870562618750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401165758980790217578 rfl
  have hInt4 : (54870562618750000000 : Int) * 1099511627776 < ((105560493918 : Int)+1) * 571528413540684206629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170362654559893989050 rfl
  have hBridge5 : (rdn q11EdgeS004G008082F04AtanRatio) = N3.frac (105560493918) 1099511627776 := root129_rdn_cert (105560493918 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105560493918 : Int) * 549755813888 = (52780246959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082F04AtanRatio) = q11EdgeS004G008082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082F04AtanUp_exact : rup q11EdgeS004G008082F04AtanRatio = q11EdgeS004G008082F04AtanUp := by
  have hBridge1 : q11EdgeS004G008082F04AtanRatio = N3.frac (54870562618750000000) (571528413540684206629) := rfl
  have hInt2 : 0 < (571528413540684206629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105560493919 : Int)-1) * 571528413540684206629 < (54870562618750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401165758980790217577 rfl
  have hInt4 : (54870562618750000000 : Int) * 1099511627776 ≤ (105560493919 : Int) * 571528413540684206629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170362654559893989051 rfl
  have hBridge5 : (rup q11EdgeS004G008082F04AtanRatio) = N3.frac (105560493919) 1099511627776 := root129_rup_cert (105560493919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F04AtanUp = N3.frac (105560493919) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105560493919 : Int) * 1099511627776 = (105560493919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082F04AtanRatio) = q11EdgeS004G008082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082F04AtanH0 : Rat := ((87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983 : Rat) / (35 * 2 ^ 390))
def q11EdgeS004G008082F04AtanH1 : Rat := ((290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691 : Rat) / (105 * 2 ^ 312))
def q11EdgeS004G008082F04AtanH2 : Rat := ((191985642375929850055495364894084198696050674892606762782091443358957783 : Rat) / (35 * 2 ^ 234))
def q11EdgeS004G008082F04AtanH3 : Rat := ((90693946522527435324100932164492562724180087221 : Rat) / (7 * 2 ^ 156))
def q11EdgeS004G008082F04AtanH4 : Rat := ((299952201247159361064805 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G008082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F04AtanP1 : Rat := ((2785754469053028747681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G008082F04AtanP2 : Rat := ((7760427961848922102678450320858615162877761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G008082F04AtanP3 : Rat := ((21618646876484722026654833435751130623478790601211234505915222241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G008082F04AtanP4 : Rat := ((60224242151046615166394186460697238624902326274582322339107002140590644051195028373121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G008082F04AtanP5 : Rat := ((167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G008082F04AtanP6 : Rat := ((467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G008082F04AtanH6_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 6 0 = q11EdgeS004G008082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082F04AtanH5_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 5 1 = q11EdgeS004G008082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2785754469053028747681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH6)) = q11EdgeS004G008082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F04AtanDown ^ 2) 5 0 q11EdgeS004G008082F04AtanH6 q11EdgeS004G008082F04AtanH5 q11EdgeS004G008082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f3339dd2101b108a : q11EdgeS004G008082F04AtanH4 = N3.frac (299952201247159361064805) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanH4_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 4 2 = q11EdgeS004G008082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH4 = N3.frac (299952201247159361064805) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3339dd2101b108a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2785754469053028747681 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-253250406277548067971 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH5) = N3.frac (-253250406277548067971) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-253250406277548067971 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299952201247159361064805 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH5)) = N3.frac (299952201247159361064805) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299952201247159361064805 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299952201247159361064805 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH5)) = q11EdgeS004G008082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F04AtanDown ^ 2) 4 1 q11EdgeS004G008082F04AtanH5 q11EdgeS004G008082F04AtanH4 q11EdgeS004G008082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2ae9b371a96fbe7 : q11EdgeS004G008082F04AtanH3 = N3.frac (90693946522527435324100932164492562724180087221) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanH3_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 3 3 = q11EdgeS004G008082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH3 = N3.frac (90693946522527435324100932164492562724180087221) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2ae9b371a96fbe7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F04AtanH4 = N3.frac (299952201247159361064805) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3339dd2101b108a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2785754469053028747681 : Int) * (299952201247159361064805 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-92843687236285294804195697182160857759385245 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH4) = N3.frac (-92843687236285294804195697182160857759385245) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-92843687236285294804195697182160857759385245 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90693946522527435324100932164492562724180087221 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH4)) = N3.frac (90693946522527435324100932164492562724180087221) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90693946522527435324100932164492562724180087221 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90693946522527435324100932164492562724180087221 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH4)) = q11EdgeS004G008082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F04AtanDown ^ 2) 3 2 q11EdgeS004G008082F04AtanH4 q11EdgeS004G008082F04AtanH3 q11EdgeS004G008082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4250ad4a00f3b2dc : q11EdgeS004G008082F04AtanH2 = N3.frac (191985642375929850055495364894084198696050674892606762782091443358957783) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanH2_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 2 4 = q11EdgeS004G008082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH2 = N3.frac (191985642375929850055495364894084198696050674892606762782091443358957783) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4250ad4a00f3b2dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F04AtanH3 = N3.frac (90693946522527435324100932164492562724180087221) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2ae9b371a96fbe7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2785754469053028747681 : Int) * (90693946522527435324100932164492562724180087221 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-252651066841187198535559849934502794516075265632812152491846981484501 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH3) = N3.frac (-252651066841187198535559849934502794516075265632812152491846981484501) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-252651066841187198535559849934502794516075265632812152491846981484501 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (191985642375929850055495364894084198696050674892606762782091443358957783 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH3)) = N3.frac (191985642375929850055495364894084198696050674892606762782091443358957783) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (191985642375929850055495364894084198696050674892606762782091443358957783 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (191985642375929850055495364894084198696050674892606762782091443358957783 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH3)) = q11EdgeS004G008082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F04AtanDown ^ 2) 2 3 q11EdgeS004G008082F04AtanH3 q11EdgeS004G008082F04AtanH2 q11EdgeS004G008082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81d0cf657d3a1cd2 : q11EdgeS004G008082F04AtanH1 = N3.frac (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanH1_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 1 5 = q11EdgeS004G008082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH1 = N3.frac (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81d0cf657d3a1cd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F04AtanH2 = N3.frac (191985642375929850055495364894084198696050674892606762782091443358957783) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4250ad4a00f3b2dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-2785754469053028747681 : Int) * (191985642375929850055495364894084198696050674892606762782091443358957783 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-534824861242763116010523996128829795732240556494767324929903917299802763909933502385838151223 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH2) = N3.frac (-534824861242763116010523996128829795732240556494767324929903917299802763909933502385838151223) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-534824861242763116010523996128829795732240556494767324929903917299802763909933502385838151223 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH2)) = N3.frac (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH2)) = q11EdgeS004G008082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F04AtanDown ^ 2) 1 4 q11EdgeS004G008082F04AtanH2 q11EdgeS004G008082F04AtanH1 q11EdgeS004G008082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_feac5ac4b3a3f069 : q11EdgeS004G008082F04AtanH0 = N3.frac (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanH0_exact : hsum (-q11EdgeS004G008082F04AtanDown ^ 2) 0 6 = q11EdgeS004G008082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge8 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (-2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F04AtanH0 = N3.frac (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_feac5ac4b3a3f069
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F04AtanH1 = N3.frac (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81d0cf657d3a1cd2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-2785754469053028747681 : Int) * (290425002983583635979412801901981963781141787246464318916407383067544694842342149691294333369691 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-269684249995419107256129511237256930114437770065216076470800414977398414987330077777524954503347770548548480843978857 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH1) = N3.frac (-269684249995419107256129511237256930114437770065216076470800414977398414987330077777524954503347770548548480843978857) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-269684249995419107256129511237256930114437770065216076470800414977398414987330077777524954503347770548548480843978857 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH1)) = N3.frac (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F04AtanDown ^ 2)) * q11EdgeS004G008082F04AtanH1)) = q11EdgeS004G008082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F04AtanDown ^ 2) 0 5 q11EdgeS004G008082F04AtanH1 q11EdgeS004G008082F04AtanH0 q11EdgeS004G008082F04AtanH1_exact hBridge33
theorem q11EdgeS004G008082F04AtanP0_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_189c74e22c0c20da : q11EdgeS004G008082F04AtanP1 = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanP1_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP1 = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_189c74e22c0c20da
  have hBridge2 : q11EdgeS004G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge10 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2785754469053028747681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04AtanP0 * (q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2785754469053028747681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2785754469053028747681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F04AtanP0 * (q11EdgeS004G008082F04AtanDown ^ 2)) = q11EdgeS004G008082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04AtanDown ^ 2) 0 q11EdgeS004G008082F04AtanP0 q11EdgeS004G008082F04AtanP1 q11EdgeS004G008082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba6052ee7931a642 : q11EdgeS004G008082F04AtanP2 = N3.frac (7760427961848922102678450320858615162877761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanP2_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP2 = N3.frac (7760427961848922102678450320858615162877761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba6052ee7931a642
  have hBridge2 : q11EdgeS004G008082F04AtanP1 = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_189c74e22c0c20da
  have hBridge3 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge10 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2785754469053028747681 : Int) * (2785754469053028747681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7760427961848922102678450320858615162877761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04AtanP1 * (q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (7760427961848922102678450320858615162877761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7760427961848922102678450320858615162877761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7760427961848922102678450320858615162877761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F04AtanP1 * (q11EdgeS004G008082F04AtanDown ^ 2)) = q11EdgeS004G008082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04AtanDown ^ 2) 1 q11EdgeS004G008082F04AtanP1 q11EdgeS004G008082F04AtanP2 q11EdgeS004G008082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_188a59bc28686d9b : q11EdgeS004G008082F04AtanP3 = N3.frac (21618646876484722026654833435751130623478790601211234505915222241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanP3_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP3 = N3.frac (21618646876484722026654833435751130623478790601211234505915222241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_188a59bc28686d9b
  have hBridge2 : q11EdgeS004G008082F04AtanP2 = N3.frac (7760427961848922102678450320858615162877761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba6052ee7931a642
  have hBridge3 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge10 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7760427961848922102678450320858615162877761 : Int) * (2785754469053028747681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (21618646876484722026654833435751130623478790601211234505915222241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04AtanP2 * (q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (21618646876484722026654833435751130623478790601211234505915222241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21618646876484722026654833435751130623478790601211234505915222241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (21618646876484722026654833435751130623478790601211234505915222241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F04AtanP2 * (q11EdgeS004G008082F04AtanDown ^ 2)) = q11EdgeS004G008082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04AtanDown ^ 2) 2 q11EdgeS004G008082F04AtanP2 q11EdgeS004G008082F04AtanP3 q11EdgeS004G008082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b445201339d0e229 : q11EdgeS004G008082F04AtanP4 = N3.frac (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanP4_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP4 = N3.frac (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b445201339d0e229
  have hBridge2 : q11EdgeS004G008082F04AtanP3 = N3.frac (21618646876484722026654833435751130623478790601211234505915222241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_188a59bc28686d9b
  have hBridge3 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge10 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21618646876484722026654833435751130623478790601211234505915222241 : Int) * (2785754469053028747681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04AtanP3 * (q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F04AtanP3 * (q11EdgeS004G008082F04AtanDown ^ 2)) = q11EdgeS004G008082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04AtanDown ^ 2) 3 q11EdgeS004G008082F04AtanP3 q11EdgeS004G008082F04AtanP4 q11EdgeS004G008082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f5ba96d1c01952f : q11EdgeS004G008082F04AtanP5 = N3.frac (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanP5_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP5 = N3.frac (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f5ba96d1c01952f
  have hBridge2 : q11EdgeS004G008082F04AtanP4 = N3.frac (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b445201339d0e229
  have hBridge3 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge10 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60224242151046615166394186460697238624902326274582322339107002140590644051195028373121 : Int) * (2785754469053028747681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04AtanP4 * (q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F04AtanP4 * (q11EdgeS004G008082F04AtanDown ^ 2)) = q11EdgeS004G008082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04AtanDown ^ 2) 4 q11EdgeS004G008082F04AtanP4 q11EdgeS004G008082F04AtanP5 q11EdgeS004G008082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0eae1c9cdfdcb205 : q11EdgeS004G008082F04AtanP6 = N3.frac (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanP6_exact : (q11EdgeS004G008082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G008082F04AtanP6 = N3.frac (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0eae1c9cdfdcb205
  have hBridge2 : q11EdgeS004G008082F04AtanP5 = N3.frac (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f5ba96d1c01952f
  have hBridge3 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52780246959 : Int) * (52780246959 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2785754469053028747681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F04AtanDown ^ 2) = (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanDown) := pow_two q11EdgeS004G008082F04AtanDown
  have hBridge10 : (q11EdgeS004G008082F04AtanDown ^ 2) = N3.frac (2785754469053028747681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167769951717609897368413079194234450499690650398287218427850627377326467900578523232703730033868869431482401 : Int) * (2785754469053028747681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F04AtanP5 * (q11EdgeS004G008082F04AtanDown ^ 2)) = N3.frac (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F04AtanP5 * (q11EdgeS004G008082F04AtanDown ^ 2)) = q11EdgeS004G008082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F04AtanDown ^ 2) 5 q11EdgeS004G008082F04AtanP5 q11EdgeS004G008082F04AtanP6 q11EdgeS004G008082F04AtanP5_exact hBridge19
def q11EdgeS004G008082F04AtanSeries : QI := ⟨((18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Rat) / (455 * 2 ^ 507)), ((18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS004G008082F04AtanShifted : QI := ⟨((18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Rat) / (455 * 2 ^ 507)), ((18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS004G008082F04AtanPositive : QI := ⟨((5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS004G008082F04AtanValue : QI := ⟨((25341732461 : Rat) / 17179869184), ((810935438753 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c74e92f2e38c7e5c : q11EdgeS004G008082F04AtanSeries.lo = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98300170f648597b : q11EdgeS004G008082F04AtanSeries.hi = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanSeries_exact : atser q11EdgeS004G008082F04AtanRatio = q11EdgeS004G008082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082F04AtanRatio q11EdgeS004G008082F04AtanDown q11EdgeS004G008082F04AtanUp q11EdgeS004G008082F04AtanH0 q11EdgeS004G008082F04AtanP6 q11EdgeS004G008082F04AtanSeries
    q11EdgeS004G008082F04AtanDown_exact q11EdgeS004G008082F04AtanUp_exact q11EdgeS004G008082F04AtanH0_exact q11EdgeS004G008082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04AtanDown = N3.frac (52780246959) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082F04AtanUp = N3.frac (105560493919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082F04AtanH0 = N3.frac (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_feac5ac4b3a3f069
  have hBridge7 : q11EdgeS004G008082F04AtanP6 = N3.frac (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0eae1c9cdfdcb205
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (52780246959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52780246959 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (52780246959 : Int) * (87990809629928214328248920313084437993264178195777384459733376810533018353166421691790431456438863264858298217443288983 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (4644176662389966549686860304149708236304205703701313402771816419354936461103803216519033555144005253804454006057126274099943952697 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanH0) = N3.frac (4644176662389966549686860304149708236304205703701313402771816419354936461103803216519033555144005253804454006057126274099943952697) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52780246959 : Int) * (467365892770142628030774762615327422589243841930051028549489594341418781648371464827587467197254366926123161741922883160421062081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) = N3.frac (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) / (13 : Rat)) = N3.frac (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((4644176662389966549686860304149708236304205703701313402771816419354936461103803216519033555144005253804454006057126274099943952697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanH0) - ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) / (13 : Rat))) = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((4644176662389966549686860304149708236304205703701313402771816419354936461103803216519033555144005253804454006057126274099943952697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (24667687240621640529117567822941582082905245194138052490314020342740812257841943013768648874844397053101982185188590396740326071060250461679 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (18247011503549364021439386405750114539625326724453136168837232436270367504670391443362214375811810890388352365651607356377348651232635242603813268573867949 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanH0) + ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) / (13 : Rat))) = N3.frac (18247011503549364021439386405750114539625326724453136168837232436270367504670391443362214375811810890388352365651607356377348651232635242603813268573867949) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((105560493919 : Int) * 549755813888 - (52780246959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G008082F04AtanUp - q11EdgeS004G008082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((18247011503549364021439386405750114539625326724453136168837232436270367504670391443362214375811810890388352365651607356377348651232635242603813268573867949 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanH0) + ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F04AtanUp - q11EdgeS004G008082F04AtanDown)) = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082F04AtanSeries.lo = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c74e92f2e38c7e5c
  have hBridge52 : q11EdgeS004G008082F04AtanSeries.hi = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98300170f648597b
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanH0) - ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) / (13 : Rat))) = q11EdgeS004G008082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanH0) + ((q11EdgeS004G008082F04AtanDown * q11EdgeS004G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F04AtanUp - q11EdgeS004G008082F04AtanDown)) = q11EdgeS004G008082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_019fb6dc0cbd9276 : q11EdgeS004G008082F04AtanShifted.lo = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4bfa1d92ce65d55 : q11EdgeS004G008082F04AtanShifted.hi = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanShifted_exact : atanS q11EdgeS004G008082F04AtanReduced = q11EdgeS004G008082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082F04AtanReduced q11EdgeS004G008082F04AtanRatio q11EdgeS004G008082F04AtanIndex q11EdgeS004G008082F04AtanSeries q11EdgeS004G008082F04AtanShifted
    q11EdgeS004G008082F04AtanIndex_exact q11EdgeS004G008082F04AtanRatio_exact q11EdgeS004G008082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04AtanSeries.lo = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c74e92f2e38c7e5c
  have hBridge5 : q11EdgeS004G008082F04AtanSeries.hi = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98300170f648597b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G008082F04AtanSeries.lo) = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G008082F04AtanSeries.hi) = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G008082F04AtanShifted.lo = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_019fb6dc0cbd9276
  have hBridge17 : q11EdgeS004G008082F04AtanShifted.hi = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4bfa1d92ce65d55
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G008082F04AtanSeries.lo) = q11EdgeS004G008082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G008082F04AtanSeries.hi) = q11EdgeS004G008082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G008082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d1bec85be5cfe953 : q11EdgeS004G008082F04AtanPositive.lo = N3.frac (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b432e0dbf5511bfc : q11EdgeS004G008082F04AtanPositive.hi = N3.frac (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F04AtanPositive_exact : atanP q11EdgeS004G008082F04AtanMagnitude = q11EdgeS004G008082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082F04AtanMagnitude q11EdgeS004G008082F04AtanReduced q11EdgeS004G008082F04AtanShifted q11EdgeS004G008082F04AtanPositive
    q11EdgeS004G008082F04AtanReduced_exact q11EdgeS004G008082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04AtanMagnitude = N3.frac (571528413540684206629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (571528413540684206629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516657850921934206628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082F04AtanShifted.lo = N3.frac (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_019fb6dc0cbd9276
  have hBridge24 : q11EdgeS004G008082F04AtanShifted.hi = N3.frac (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4bfa1d92ce65d55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (18247011503722752155032376696921821905293770409647913043216207274361299684434740093406525088355114024774813406530235439099545918495504972698304988521910189 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F04AtanShifted.hi) = N3.frac (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (18247011503547637283332542890913076309877720813707332801673642772596045523246399586504165439800847084967113257857890217624385449904863419778839051041550419 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F04AtanShifted.lo) = N3.frac (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082F04AtanPositive.lo = N3.frac (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1bec85be5cfe953
  have hBridge46 : q11EdgeS004G008082F04AtanPositive.hi = N3.frac (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b432e0dbf5511bfc
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F04AtanShifted.hi) = q11EdgeS004G008082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F04AtanShifted.lo) = q11EdgeS004G008082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082F04AtanValue_exact : atanI q11EdgeS004G008082F04AtanArgument = q11EdgeS004G008082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082F04AtanArgument q11EdgeS004G008082F04AtanMagnitude q11EdgeS004G008082F04AtanPositive q11EdgeS004G008082F04AtanValue
    q11EdgeS004G008082F04AtanMagnitude_exact q11EdgeS004G008082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04AtanArgument = N3.frac (571528413540684206629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (571528413540684206629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571528413540684206629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F04AtanPositive.lo = N3.frac (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1bec85be5cfe953
  have hBridge10 : q11EdgeS004G008082F04AtanPositive.hi = N3.frac (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b432e0dbf5511bfc
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1621870877504 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3332810553916863433418001419696953833367470111305501810691353821262746232389039791903000752876010223175759619323752147649755588598016715254903193336150159012133972475904 rfl
  have hInt13 : (5363715446079308790537746419939840616601036675053938008860955451807191885090332579582247036502086662803079587768932044361430148858234538420081983290577516612170575316679 : Int) * 1099511627776 < ((1621870877504 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 303402157491204317695283033566126279568497005270656585829392205308886768988223202413131795972345224831206790046462286698862213473218279469863603668649840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS004G008082F04AtanPositive.lo) = N3.frac (1621870877504) 1099511627776 := root129_rdn_cert (1621870877504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1621870877506 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3369022896649585127993580885640761269616317390532661308247976093292297531473051964489622841324528270660010133118181842331141185012519246773425786863965729395861018902527 rfl
  have hInt17 : (5363715446082648841667145627074623447944952431959622997162576901574743204744527887376664490459974468173214101615475328053551629247039680738757024538641969669595678832953 : Int) * 1099511627776 ≤ (1621870877506 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267189814758482623119703567622318843319649726043497088272769933279335469904211029826509707523827177346956276252032592017476617058715747951341010140834270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS004G008082F04AtanPositive.hi) = N3.frac (1621870877506) 1099511627776 := root129_rup_cert (1621870877506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082F04AtanValue.lo = N3.frac (25341732461) (17179869184) := rfl
  have hBridge20 : q11EdgeS004G008082F04AtanValue.hi = N3.frac (810935438753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621870877504 : Int) * 17179869184 = (25341732461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082F04AtanPositive.lo) = q11EdgeS004G008082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621870877506 : Int) * 549755813888 = (810935438753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082F04AtanPositive.hi) = q11EdgeS004G008082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082F04 : EV := ⟨⟨((7692449540345 : Rat) / 1099511627776), ((7692449542239 : Rat) / 1099511627776)⟩, ⟨((523557629243 : Rat) / 274877906944), ((2094230517255 : Rat) / 1099511627776)⟩, ⟨((25341732461 : Rat) / 17179869184), ((810935438753 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G008082F04AtU_exact : edge q11EdgeS004G008082F04U q11EdgeS004G008082Y = q11EdgeS004G008082F04 := by
  refine q11Edge082_exact q11EdgeS004G008082F04U q11EdgeS004G008082Y q11EdgeS004G008082F04LogArgument q11EdgeS004G008082F04AtanArgument q11EdgeS004G008082F04LogValue q11EdgeS004G008082F04AtanValue q11EdgeS004G008082F04
    q11EdgeS004G008082F04LogArgument_exact q11EdgeS004G008082F04AtanArgument_exact q11EdgeS004G008082F04LogValue_exact q11EdgeS004G008082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F04U = N3.frac (571528413540684206629) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (571528413540684206629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571528413540684206629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082F04LogValue.lo = N3.frac (523557629243) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G008082F04LogValue.hi = N3.frac (2094230517255) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (523557629243 : Int) * (274877906944 : Int) = (523557629243 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) = N3.frac (523557629243) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2094230517255 : Int) * (1099511627776 : Int) = (2094230517255 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) = N3.frac (2094230517255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082F04AtanValue.lo = N3.frac (25341732461) (17179869184) := rfl
  have hBridge37 : q11EdgeS004G008082F04AtanValue.hi = N3.frac (810935438753) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((523557629243 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (248679722299 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) - (1 : Rat)) = N3.frac (248679722299) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (571528413540684206629 : Int) * (248679722299 : Int) * (23494865770453846822349701120000 : Int) = (142127527165285379842954854920071 : Int) * 85473823748375605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) - (1 : Rat))) = N3.frac (142127527165285379842954854920071) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18355363883167067829960704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (25341732461 : Int) * (18355363883167067829960704 : Int) = (17381438973361375528046875 : Int) * 17094764749675121 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.lo) = N3.frac (17381438973361375528046875) (18355363883167067829960704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18355363883167067829960704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((142127527165285379842954854920071 : Int) * 18355363883167067829960704 + (17381438973361375528046875 : Int) * 23494865770453846822349701120000) * (23494865770453846822349701120000 : Int) = (164375769051187940518854854920071 : Int) * 23494865770453846822349701120000 * 18355363883167067829960704 := rfl
  have hBridge57 : ((q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.lo)) = N3.frac (164375769051187940518854854920071) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2094230517255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (994718889479 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) - (1 : Rat)) = N3.frac (994718889479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (571528413540684206629 : Int) * (994718889479 : Int) * (93979463081815387289398804480000 : Int) = (568510108822884060403833050156291 : Int) * 85473823748375605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) - (1 : Rat))) = N3.frac (568510108822884060403833050156291) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (810935438753 : Int) * (587371644261346170558742528 : Int) = (556206047148249898930234375 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.hi) = N3.frac (556206047148249898930234375) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((568510108822884060403833050156291 : Int) * 587371644261346170558742528 + (556206047148249898930234375 : Int) * 93979463081815387289398804480000) * (93979463081815387289398804480000 : Int) = (657503076366604044232670550156291 : Int) * 93979463081815387289398804480000 * 587371644261346170558742528 := rfl
  have hBridge77 : ((q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.hi)) = N3.frac (657503076366604044232670550156291) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23494865770453846822349701120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7692449540345 : Int) * 23494865770453846822349701120000 ≤ (164375769051187940518854854920071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8327275766170299255455897092096 rfl
  have hInt80 : (164375769051187940518854854920071 : Int) * 1099511627776 < ((7692449540345 : Int)+1) * 23494865770453846822349701120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15167590004283547566893804027903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.lo))) = N3.frac (7692449540345) 1099511627776 := root129_rdn_cert (7692449540345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93979463081815387289398804480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7692449542239 : Int)-1) * 93979463081815387289398804480000 < (657503076366604044232670550156291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88651703167784329480504990498815 rfl
  have hInt84 : (657503076366604044232670550156291 : Int) * 1099511627776 ≤ (7692449542239 : Int) * 93979463081815387289398804480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5327759914031057808893813981184 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.hi))) = N3.frac (7692449542239) 1099511627776 := root129_rup_cert (7692449542239 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082F04.g.lo = N3.frac (7692449540345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7692449540345 : Int) * 1099511627776 = (7692449540345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.lo))) = q11EdgeS004G008082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082F04.g.hi = N3.frac (7692449542239) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7692449542239 : Int) * 1099511627776 = (7692449542239 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F04AtanValue.hi))) = q11EdgeS004G008082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082F04.l.lo = N3.frac (523557629243) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (523557629243 : Int) * 274877906944 = (523557629243 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.lo) = q11EdgeS004G008082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082F04.l.hi = N3.frac (2094230517255) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2094230517255 : Int) * 1099511627776 = (2094230517255 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F04LogValue.hi) = q11EdgeS004G008082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082F04.a.lo = N3.frac (25341732461) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25341732461 : Int) * 17179869184 = (25341732461 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS004G008082F04AtanValue.lo = q11EdgeS004G008082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082F04.a.hi = N3.frac (810935438753) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (810935438753 : Int) * 549755813888 = (810935438753 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G008082F04AtanValue.hi = q11EdgeS004G008082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082F04_exact : edge (q11EdgeS004G008082X + frequencyEdge 4) q11EdgeS004G008082Y = q11EdgeS004G008082F04 := by
  rw [q11EdgeS004G008082F04U_exact]
  exact q11EdgeS004G008082F04AtU_exact

end Li2Lean.P0.Q11Data
end
