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
def q11EdgeS004G008082P04U : Rat := ((122790838861712280379 : Rat) / 85473823748375605000)
def q11EdgeS004G008082P04LogArgument : Rat := ((18088368750461155645656351859976308383641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082P04AtanArgument : Rat := ((122790838861712280379 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082P04U_exact : q11EdgeS004G008082X - pinnedEdge 4 = q11EdgeS004G008082P04U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (24 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (122790838861712280379 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 4) = N3.frac (122790838861712280379) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P04U = N3.frac (122790838861712280379) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122790838861712280379 : Int) * 85473823748375605000 = (122790838861712280379 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 4) = q11EdgeS004G008082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P04LogArgument_exact : q11EdgeS004G008082P04U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P04LogArgument := by
  have hBridge1 : q11EdgeS004G008082P04U = N3.frac (122790838861712280379) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122790838861712280379 : Int) * (122790838861712280379 : Int) * (7305774546168377558641876159116025000000 : Int) = (15077590108362990787804789359976308383641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082P04U * q11EdgeS004G008082P04U) = N3.frac (15077590108362990787804789359976308383641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04U ^ 2) = (q11EdgeS004G008082P04U * q11EdgeS004G008082P04U) := pow_two q11EdgeS004G008082P04U
  have hBridge8 : (q11EdgeS004G008082P04U ^ 2) = N3.frac (15077590108362990787804789359976308383641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((15077590108362990787804789359976308383641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (18088368750461155645656351859976308383641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P04U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (18088368750461155645656351859976308383641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P04LogArgument = N3.frac (18088368750461155645656351859976308383641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18088368750461155645656351859976308383641 : Int) * 7305774546168377558641876159116025000000 = (18088368750461155645656351859976308383641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P04U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P04AtanArgument_exact : q11EdgeS004G008082P04U / q11EdgeS004G008082Y = q11EdgeS004G008082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P04U = N3.frac (122790838861712280379) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (122790838861712280379 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (122790838861712280379 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P04U / q11EdgeS004G008082Y) = N3.frac (122790838861712280379) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P04AtanArgument = N3.frac (122790838861712280379) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122790838861712280379 : Int) * 54870562618750000000 = (122790838861712280379 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P04U / q11EdgeS004G008082Y) = q11EdgeS004G008082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P04LogK : Int := 1
def q11EdgeS004G008082P04LogDown : Rat := ((680570268181 : Rat) / 549755813888)
def q11EdgeS004G008082P04LogUp : Rat := ((1361140536363 : Rat) / 1099511627776)
def q11EdgeS004G008082P04LogY : Rat := ((130814454293 : Rat) / 1230326082069)
theorem q11EdgeS004G008082P04LogK_exact : logRed q11EdgeS004G008082P04LogArgument = q11EdgeS004G008082P04LogK := by
  have hBridge1 : q11EdgeS004G008082P04LogArgument = N3.frac (18088368750461155645656351859976308383641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1366435151680013150949313735033442518039 : Int) * 18088368750461155645656351859976308383641 + (3383157082248504337274433429689752618923 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P04LogArgument.num = (18088368750461155645656351859976308383641 : Int) ∧ q11EdgeS004G008082P04LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-1366435151680013150949313735033442518039) (3383157082248504337274433429689752618923) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18088368750461155645656351859976308383641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18088368750461155645656351859976308383641 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18088368750461155645656351859976308383641 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14611549092336755117283752318232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18088368750461155645656351859976308383641 : Int) * 1 * (14611549092336755117283752318232050000000 : Int) = (18088368750461155645656351859976308383641 : Int) * 7305774546168377558641876159116025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P04LogArgument / pow2z (1 : Int)) = N3.frac (18088368750461155645656351859976308383641) (14611549092336755117283752318232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14611549092336755117283752318232050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14611549092336755117283752318232049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (18088368750461155645656351859976308383641 : Int) * 3 ≤ (4 : Int) * 14611549092336755117283752318232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4181090117963553532165953692999274849077 rfl
  have hBridge42 : (q11EdgeS004G008082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14611549092336755117283752318232050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14611549092336755117283752318232049999999 rfl
  have hInt45 : (2 : Int) * 14611549092336755117283752318232050000000 ≤ (18088368750461155645656351859976308383641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25042008066709956702401550943464825150923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18088368750461155645656351859976308383641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G008082P04LogDown_exact : rdn (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK) = q11EdgeS004G008082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogArgument = N3.frac (18088368750461155645656351859976308383641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14611549092336755117283752318232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18088368750461155645656351859976308383641 : Int) * 1 * (14611549092336755117283752318232050000000 : Int) = (18088368750461155645656351859976308383641 : Int) * 7305774546168377558641876159116025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK) = N3.frac (18088368750461155645656351859976308383641) (14611549092336755117283752318232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14611549092336755117283752318232050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1361140536362 : Int) * 14611549092336755117283752318232050000000 ≤ (18088368750461155645656351859976308383641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9131270347452850490022607113669299612416 rfl
  have hInt18 : (18088368750461155645656351859976308383641 : Int) * 1099511627776 < ((1361140536362 : Int)+1) * 14611549092336755117283752318232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5480278744883904627261145204562750387583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK)) = N3.frac (1361140536362) 1099511627776 := root129_rdn_cert (1361140536362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P04LogDown = N3.frac (680570268181) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1361140536362 : Int) * 549755813888 = (680570268181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK)) = q11EdgeS004G008082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P04LogUp_exact : rup (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK) = q11EdgeS004G008082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogArgument = N3.frac (18088368750461155645656351859976308383641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14611549092336755117283752318232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18088368750461155645656351859976308383641 : Int) * 1 * (14611549092336755117283752318232050000000 : Int) = (18088368750461155645656351859976308383641 : Int) * 7305774546168377558641876159116025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK) = N3.frac (18088368750461155645656351859976308383641) (14611549092336755117283752318232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14611549092336755117283752318232050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1361140536363 : Int)-1) * 14611549092336755117283752318232050000000 < (18088368750461155645656351859976308383641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9131270347452850490022607113669299612415 rfl
  have hInt18 : (18088368750461155645656351859976308383641 : Int) * 1099511627776 ≤ (1361140536363 : Int) * 14611549092336755117283752318232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5480278744883904627261145204562750387584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK)) = N3.frac (1361140536363) 1099511627776 := root129_rup_cert (1361140536363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P04LogUp = N3.frac (1361140536363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1361140536363 : Int) * 1099511627776 = (1361140536363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P04LogArgument / pow2z q11EdgeS004G008082P04LogK)) = q11EdgeS004G008082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P04LogY_exact : logCoordinate q11EdgeS004G008082P04LogDown = q11EdgeS004G008082P04LogY := by
  have hBridge1 : q11EdgeS004G008082P04LogDown = N3.frac (680570268181) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((680570268181 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (130814454293 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P04LogDown - (1 : Rat)) = N3.frac (130814454293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((680570268181 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1230326082069 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P04LogDown + (1 : Rat)) = N3.frac (1230326082069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130814454293 : Int) * 549755813888 * (1230326082069 : Int) = (130814454293 : Int) * 549755813888 * (1230326082069 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P04LogDown - (1 : Rat)) / (q11EdgeS004G008082P04LogDown + (1 : Rat))) = N3.frac (130814454293) (1230326082069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P04LogDown = ((q11EdgeS004G008082P04LogDown - (1 : Rat)) / (q11EdgeS004G008082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P04LogDown = N3.frac (130814454293) (1230326082069) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt23 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130814454293 : Int) * 1230326082069 = (130814454293 : Int) * 1230326082069 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P04LogDown = q11EdgeS004G008082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P04LogH0 : Rat := ((48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204 : Rat) / 48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895)
def q11EdgeS004G008082P04LogH1 : Rat := ((10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541 : Rat) / 32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695)
def q11EdgeS004G008082P04LogH2 : Rat := ((4273613861853053558083531236698175367883929467288910826058340762918923424 : Rat) / 21195397469919076108213539847867210431052290873469760142226931952502545495)
def q11EdgeS004G008082P04LogH3 : Rat := ((403617547243751806006137876404013378333727459385 : Rat) / 2800471124992590616567373885820985232151803312259)
def q11EdgeS004G008082P04LogH4 : Rat := ((207465885721970264588852 : Rat) / 1850080550045756995169819)
def q11EdgeS004G008082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P04LogP1 : Rat := ((17112421451975386129849 : Rat) / 1513702268219255723320761)
def q11EdgeS004G008082P04LogP2 : Rat := ((292834967950027382464823176084099810288762801 : Rat) / 2291294556812119595373305906580806099033293619121)
def q11EdgeS004G008082P04LogP3 : Rat := ((5011115387436573241801654533159439377713245428985835710601746947049 : Rat) / 3468337767804939726798579247832816252354011233840506205091679774045871081)
def q11EdgeS004G008082P04LogP4 : Rat := ((85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601 : Rat) / 5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641)
def q11EdgeS004G008082P04LogP5 : Rat := ((1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249 : Rat) / 7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801)
def q11EdgeS004G008082P04LogP6 : Rat := ((25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401 : Rat) / 12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561)
theorem q11EdgeS004G008082P04LogH6_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 6 0 = q11EdgeS004G008082P04LogH6 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P04LogH5_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 5 1 = q11EdgeS004G008082P04LogH5 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17112421451975386129849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1513702268219255723320761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH6)) = q11EdgeS004G008082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 5 0 q11EdgeS004G008082P04LogH6 q11EdgeS004G008082P04LogH5 q11EdgeS004G008082P04LogH6_exact hBridge32
theorem q11EdgeS004G008082P04LogH4_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 4 2 = q11EdgeS004G008082P04LogH4 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH4 = N3.frac (207465885721970264588852) (1850080550045756995169819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16650724950411812956528371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17112421451975386129849 : Int) * (1 : Int) * (16650724950411812956528371 : Int) = (17112421451975386129849 : Int) * 1513702268219255723320761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH5) = N3.frac (17112421451975386129849) (16650724950411812956528371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16650724950411812956528371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1850080550045756995169819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16650724950411812956528371 + (17112421451975386129849 : Int) * 9) * (1850080550045756995169819 : Int) = (207465885721970264588852 : Int) * 9 * 16650724950411812956528371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH5)) = N3.frac (207465885721970264588852) (1850080550045756995169819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1850080550045756995169819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1850080550045756995169819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207465885721970264588852 : Int) * 1850080550045756995169819 = (207465885721970264588852 : Int) * 1850080550045756995169819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH5)) = q11EdgeS004G008082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 4 1 q11EdgeS004G008082P04LogH5 q11EdgeS004G008082P04LogH4 q11EdgeS004G008082P04LogH5_exact hBridge32
theorem q11EdgeS004G008082P04LogH3_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 3 3 = q11EdgeS004G008082P04LogH3 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH3 = N3.frac (403617547243751806006137876404013378333727459385) (2800471124992590616567373885820985232151803312259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P04LogH4 = N3.frac (207465885721970264588852) (1850080550045756995169819) := rfl
  have hInt19 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1850080550045756995169819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2800471124992590616567373885820985232151803312259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17112421451975386129849 : Int) * (207465885721970264588852 : Int) * (2800471124992590616567373885820985232151803312259 : Int) = (3550243673381717925084464143872630883469843348 : Int) * 1513702268219255723320761 * 1850080550045756995169819 := rfl
  have hBridge23 : ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH4) = N3.frac (3550243673381717925084464143872630883469843348) (2800471124992590616567373885820985232151803312259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2800471124992590616567373885820985232151803312259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2800471124992590616567373885820985232151803312259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2800471124992590616567373885820985232151803312259 + (3550243673381717925084464143872630883469843348 : Int) * 7) * (2800471124992590616567373885820985232151803312259 : Int) = (403617547243751806006137876404013378333727459385 : Int) * 7 * 2800471124992590616567373885820985232151803312259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH4)) = N3.frac (403617547243751806006137876404013378333727459385) (2800471124992590616567373885820985232151803312259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2800471124992590616567373885820985232151803312259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2800471124992590616567373885820985232151803312259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403617547243751806006137876404013378333727459385 : Int) * 2800471124992590616567373885820985232151803312259 = (403617547243751806006137876404013378333727459385 : Int) * 2800471124992590616567373885820985232151803312259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH4)) = q11EdgeS004G008082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 3 2 q11EdgeS004G008082P04LogH4 q11EdgeS004G008082P04LogH3 q11EdgeS004G008082P04LogH4_exact hBridge32
theorem q11EdgeS004G008082P04LogH2_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 2 4 = q11EdgeS004G008082P04LogH2 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH2 = N3.frac (4273613861853053558083531236698175367883929467288910826058340762918923424) (21195397469919076108213539847867210431052290873469760142226931952502545495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P04LogH3 = N3.frac (403617547243751806006137876404013378333727459385) (2800471124992590616567373885820985232151803312259) := rfl
  have hInt19 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2800471124992590616567373885820985232151803312259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4239079493983815221642707969573442086210458174693952028445386390500509099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17112421451975386129849 : Int) * (403617547243751806006137876404013378333727459385 : Int) * (4239079493983815221642707969573442086210458174693952028445386390500509099 : Int) = (6906873573847667288164653424946656334694258518991759522590874483682865 : Int) * 1513702268219255723320761 * 2800471124992590616567373885820985232151803312259 := rfl
  have hBridge23 : ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH3) = N3.frac (6906873573847667288164653424946656334694258518991759522590874483682865) (4239079493983815221642707969573442086210458174693952028445386390500509099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4239079493983815221642707969573442086210458174693952028445386390500509099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21195397469919076108213539847867210431052290873469760142226931952502545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4239079493983815221642707969573442086210458174693952028445386390500509099 + (6906873573847667288164653424946656334694258518991759522590874483682865 : Int) * 5) * (21195397469919076108213539847867210431052290873469760142226931952502545495 : Int) = (4273613861853053558083531236698175367883929467288910826058340762918923424 : Int) * 5 * 4239079493983815221642707969573442086210458174693952028445386390500509099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH3)) = N3.frac (4273613861853053558083531236698175367883929467288910826058340762918923424) (21195397469919076108213539847867210431052290873469760142226931952502545495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21195397469919076108213539847867210431052290873469760142226931952502545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21195397469919076108213539847867210431052290873469760142226931952502545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4273613861853053558083531236698175367883929467288910826058340762918923424 : Int) * 21195397469919076108213539847867210431052290873469760142226931952502545495 = (4273613861853053558083531236698175367883929467288910826058340762918923424 : Int) * 21195397469919076108213539847867210431052290873469760142226931952502545495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH3)) = q11EdgeS004G008082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 2 3 q11EdgeS004G008082P04LogH3 q11EdgeS004G008082P04LogH2 q11EdgeS004G008082P04LogH3_exact hBridge32
theorem q11EdgeS004G008082P04LogH1_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 1 5 = q11EdgeS004G008082P04LogH1 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH1 = N3.frac (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541) (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P04LogH2 = N3.frac (4273613861853053558083531236698175367883929467288910826058340762918923424) (21195397469919076108213539847867210431052290873469760142226931952502545495) := rfl
  have hInt19 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21195397469919076108213539847867210431052290873469760142226931952502545495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17112421451975386129849 : Int) * (4273613861853053558083531236698175367883929467288910826058340762918923424 : Int) * (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) = (73131881527033568002382383230264429240363305127605968206008299221825013190913894991100951682976 : Int) * 1513702268219255723320761 * 21195397469919076108213539847867210431052290873469760142226931952502545495 := rfl
  have hBridge23 : ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH2) = N3.frac (73131881527033568002382383230264429240363305127605968206008299221825013190913894991100951682976) (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 + (73131881527033568002382383230264429240363305127605968206008299221825013190913894991100951682976 : Int) * 3) * (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) = (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541 : Int) * 3 * 32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH2)) = N3.frac (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541) (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541 : Int) * 32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 = (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541 : Int) * 32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH2)) = q11EdgeS004G008082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 1 4 q11EdgeS004G008082P04LogH2 q11EdgeS004G008082P04LogH1 q11EdgeS004G008082P04LogH2_exact hBridge32
theorem q11EdgeS004G008082P04LogH0_exact : hsum (q11EdgeS004G008082P04LogY ^ 2) 0 6 = q11EdgeS004G008082P04LogH0 := by
  have hBridge1 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt2 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge6 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge8 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P04LogH0 = N3.frac (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204) (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P04LogH1 = N3.frac (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541) (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695) := rfl
  have hInt19 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17112421451975386129849 : Int) * (10767638956868760062937576839054287789772772907781646944222204005445276319808674845612196578523541 : Int) * (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) = (184260375872646839182536643287793425662354198047349821082050943122156060038080517835474854931353966916715867086529275309 : Int) * 1513702268219255723320761 * 32083521226025179484805583367472070081597228807962122928048587118670353919853282851863286880521695 := rfl
  have hBridge23 : ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH1) = N3.frac (184260375872646839182536643287793425662354198047349821082050943122156060038080517835474854931353966916715867086529275309) (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 + (184260375872646839182536643287793425662354198047349821082050943122156060038080517835474854931353966916715867086529275309 : Int) * 1) * (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) = (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204 : Int) * 1 * 48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH1)) = N3.frac (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204) (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204 : Int) * 48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 = (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204 : Int) * 48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P04LogY ^ 2) * q11EdgeS004G008082P04LogH1)) = q11EdgeS004G008082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 0 5 q11EdgeS004G008082P04LogH1 q11EdgeS004G008082P04LogH0 q11EdgeS004G008082P04LogH1_exact hBridge32
theorem q11EdgeS004G008082P04LogP0_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P04LogP0 := by
  have hBridge1 : q11EdgeS004G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P04LogP1_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P04LogP1 := by
  have hBridge1 : q11EdgeS004G008082P04LogP1 = N3.frac (17112421451975386129849) (1513702268219255723320761) := rfl
  have hBridge2 : q11EdgeS004G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt4 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge8 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge10 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17112421451975386129849 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1 * 1513702268219255723320761 := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogP0 * (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17112421451975386129849 : Int) * 1513702268219255723320761 = (17112421451975386129849 : Int) * 1513702268219255723320761 := rfl
  have hBridge19 : (q11EdgeS004G008082P04LogP0 * (q11EdgeS004G008082P04LogY ^ 2)) = q11EdgeS004G008082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 0 q11EdgeS004G008082P04LogP0 q11EdgeS004G008082P04LogP1 q11EdgeS004G008082P04LogP0_exact hBridge19
theorem q11EdgeS004G008082P04LogP2_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P04LogP2 := by
  have hBridge1 : q11EdgeS004G008082P04LogP2 = N3.frac (292834967950027382464823176084099810288762801) (2291294556812119595373305906580806099033293619121) := rfl
  have hBridge2 : q11EdgeS004G008082P04LogP1 = N3.frac (17112421451975386129849) (1513702268219255723320761) := rfl
  have hBridge3 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt4 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge8 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge10 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge9.trans hBridge8
  have hInt11 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2291294556812119595373305906580806099033293619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17112421451975386129849 : Int) * (17112421451975386129849 : Int) * (2291294556812119595373305906580806099033293619121 : Int) = (292834967950027382464823176084099810288762801 : Int) * 1513702268219255723320761 * 1513702268219255723320761 := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogP1 * (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (292834967950027382464823176084099810288762801) (2291294556812119595373305906580806099033293619121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2291294556812119595373305906580806099033293619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291294556812119595373305906580806099033293619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292834967950027382464823176084099810288762801 : Int) * 2291294556812119595373305906580806099033293619121 = (292834967950027382464823176084099810288762801 : Int) * 2291294556812119595373305906580806099033293619121 := rfl
  have hBridge19 : (q11EdgeS004G008082P04LogP1 * (q11EdgeS004G008082P04LogY ^ 2)) = q11EdgeS004G008082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 1 q11EdgeS004G008082P04LogP1 q11EdgeS004G008082P04LogP2 q11EdgeS004G008082P04LogP1_exact hBridge19
theorem q11EdgeS004G008082P04LogP3_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P04LogP3 := by
  have hBridge1 : q11EdgeS004G008082P04LogP3 = N3.frac (5011115387436573241801654533159439377713245428985835710601746947049) (3468337767804939726798579247832816252354011233840506205091679774045871081) := rfl
  have hBridge2 : q11EdgeS004G008082P04LogP2 = N3.frac (292834967950027382464823176084099810288762801) (2291294556812119595373305906580806099033293619121) := rfl
  have hBridge3 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt4 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge8 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge10 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge9.trans hBridge8
  have hInt11 : (2291294556812119595373305906580806099033293619121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3468337767804939726798579247832816252354011233840506205091679774045871081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292834967950027382464823176084099810288762801 : Int) * (17112421451975386129849 : Int) * (3468337767804939726798579247832816252354011233840506205091679774045871081 : Int) = (5011115387436573241801654533159439377713245428985835710601746947049 : Int) * 2291294556812119595373305906580806099033293619121 * 1513702268219255723320761 := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogP2 * (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (5011115387436573241801654533159439377713245428985835710601746947049) (3468337767804939726798579247832816252354011233840506205091679774045871081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3468337767804939726798579247832816252354011233840506205091679774045871081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3468337767804939726798579247832816252354011233840506205091679774045871081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5011115387436573241801654533159439377713245428985835710601746947049 : Int) * 3468337767804939726798579247832816252354011233840506205091679774045871081 = (5011115387436573241801654533159439377713245428985835710601746947049 : Int) * 3468337767804939726798579247832816252354011233840506205091679774045871081 := rfl
  have hBridge19 : (q11EdgeS004G008082P04LogP2 * (q11EdgeS004G008082P04LogY ^ 2)) = q11EdgeS004G008082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 2 q11EdgeS004G008082P04LogP2 q11EdgeS004G008082P04LogP3 q11EdgeS004G008082P04LogP2_exact hBridge19
theorem q11EdgeS004G008082P04LogP4_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P04LogP4 := by
  have hBridge1 : q11EdgeS004G008082P04LogP4 = N3.frac (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601) (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641) := rfl
  have hBridge2 : q11EdgeS004G008082P04LogP3 = N3.frac (5011115387436573241801654533159439377713245428985835710601746947049) (3468337767804939726798579247832816252354011233840506205091679774045871081) := rfl
  have hBridge3 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt4 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge8 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge10 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge9.trans hBridge8
  have hInt11 : (3468337767804939726798579247832816252354011233840506205091679774045871081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5011115387436573241801654533159439377713245428985835710601746947049 : Int) * (17112421451975386129849 : Int) * (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 : Int) = (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601 : Int) * 3468337767804939726798579247832816252354011233840506205091679774045871081 * 1513702268219255723320761 := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogP3 * (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601) (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601 : Int) * 5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 = (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601 : Int) * 5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 := rfl
  have hBridge19 : (q11EdgeS004G008082P04LogP3 * (q11EdgeS004G008082P04LogY ^ 2)) = q11EdgeS004G008082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 3 q11EdgeS004G008082P04LogP3 q11EdgeS004G008082P04LogP4 q11EdgeS004G008082P04LogP3_exact hBridge19
theorem q11EdgeS004G008082P04LogP5_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P04LogP5 := by
  have hBridge1 : q11EdgeS004G008082P04LogP5 = N3.frac (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249) (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801) := rfl
  have hBridge2 : q11EdgeS004G008082P04LogP4 = N3.frac (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601) (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641) := rfl
  have hBridge3 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt4 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge8 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge10 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge9.trans hBridge8
  have hInt11 : (5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85752318454293564288917774291808528693497524818895167551947146633557845481719575241365601 : Int) * (17112421451975386129849 : Int) * (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 : Int) = (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249 : Int) * 5250030746076847552059095460131793286079546532211983751862496073964239732339628103032174216812641 * 1513702268219255723320761 := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogP4 * (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249) (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249 : Int) * 7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 = (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249 : Int) * 7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 := rfl
  have hBridge19 : (q11EdgeS004G008082P04LogP4 * (q11EdgeS004G008082P04LogY ^ 2)) = q11EdgeS004G008082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 4 q11EdgeS004G008082P04LogP4 q11EdgeS004G008082P04LogP5 q11EdgeS004G008082P04LogP4_exact hBridge19
theorem q11EdgeS004G008082P04LogP6_exact : (q11EdgeS004G008082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P04LogP6 := by
  have hBridge1 : q11EdgeS004G008082P04LogP6 = N3.frac (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401) (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561) := rfl
  have hBridge2 : q11EdgeS004G008082P04LogP5 = N3.frac (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249) (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801) := rfl
  have hBridge3 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hInt4 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge8 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge10 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge9.trans hBridge8
  have hInt11 : (7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1467429813873877974611636463835395981546430075511547974401142490976879842489825983620838420658086804613067924249 : Int) * (17112421451975386129849 : Int) * (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 : Int) = (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401 : Int) * 7946983448557355530529414603759851887529023945334065818641852243298477727251064967676634931026847712895705591953482539801 * 1513702268219255723320761 := rfl
  have hBridge15 : (q11EdgeS004G008082P04LogP5 * (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401) (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401 : Int) * 12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 = (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401 : Int) * 12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 := rfl
  have hBridge19 : (q11EdgeS004G008082P04LogP5 * (q11EdgeS004G008082P04LogY ^ 2)) = q11EdgeS004G008082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04LogY ^ 2) 5 q11EdgeS004G008082P04LogP5 q11EdgeS004G008082P04LogP6 q11EdgeS004G008082P04LogP5_exact hBridge19
def q11EdgeS004G008082P04LogPositive : QI := ⟨((996821697031 : Rat) / 1099511627776), ((498410848517 : Rat) / 549755813888)⟩
theorem q11EdgeS004G008082P04LogPositive_exact : logPos q11EdgeS004G008082P04LogArgument q11EdgeS004G008082P04LogK = q11EdgeS004G008082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P04LogArgument q11EdgeS004G008082P04LogK q11EdgeS004G008082P04LogDown q11EdgeS004G008082P04LogUp q11EdgeS004G008082P04LogY q11EdgeS004G008082P04LogH0 q11EdgeS004G008082P04LogP6 q11EdgeS004G008082P04LogPositive
    q11EdgeS004G008082P04LogDown_exact q11EdgeS004G008082P04LogUp_exact q11EdgeS004G008082P04LogY_exact q11EdgeS004G008082P04LogH0_exact q11EdgeS004G008082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P04LogDown = N3.frac (680570268181) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082P04LogUp = N3.frac (1361140536363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P04LogY = N3.frac (130814454293) (1230326082069) := rfl
  have hBridge7 : q11EdgeS004G008082P04LogH0 = N3.frac (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204) (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895) := rfl
  have hBridge8 : q11EdgeS004G008082P04LogP6 = N3.frac (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401) (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (680570268181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680570268180 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1230326082069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230326082068 rfl
  have hInt15 : (0 : Int) * 1230326082069 ≤ (130814454293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130814454293 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G008082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130814454293 : Int) * (48749159228167597303528959221820221627228611641755529823893370207723964393239033098081577211206534434612694484580033685204 : Int) * (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) = (6377094661675309315606119083724662230318227301872276446427697616344034455680126973432506668080727606179572919810668009813519008380772 : Int) * 1230326082069 * 48564898852294950464346422578532428201566257443708180002811319264601808333200952580246102356275180467695978617493504409895 := rfl
  have hBridge21 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0) = N3.frac (6377094661675309315606119083724662230318227301872276446427697616344034455680126973432506668080727606179572919810668009813519008380772) (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6377094661675309315606119083724662230318227301872276446427697616344034455680126973432506668080727606179572919810668009813519008380772 : Int) * (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) = (12754189323350618631212238167449324460636454603744552892855395232688068911360253946865013336161455212359145839621336019627038016761544 : Int) * 1 * 59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) = N3.frac (12754189323350618631212238167449324460636454603744552892855395232688068911360253946865013336161455212359145839621336019627038016761544) (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14800043812884292524045086499168971995782331666634446844029140974558130166929248951985929045330548174255768391425446213660026380931650867480932603874763492709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130814454293 : Int) * (25111277426203597548280081461804342696955264914074342408813015249158558259390325644274062114595815422834966041874866027862792009808401 : Int) * (14800043812884292524045086499168971995782331666634446844029140974558130166929248951985929045330548174255768391425446213660026380931650867480932603874763492709 : Int) = (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * 1230326082069 * 12029366871582151998876276778180590418539034863568188127253678747727000014404381253287961051982054024007114126813216123390217186680535544072108561 := rfl
  have hBridge31 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) = N3.frac (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493) (14800043812884292524045086499168971995782331666634446844029140974558130166929248951985929045330548174255768391425446213660026380931650867480932603874763492709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1230326082069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (130814454293 : Int) * (130814454293 : Int) * (1513702268219255723320761 : Int) = (17112421451975386129849 : Int) * 1230326082069 * 1230326082069 := rfl
  have hBridge36 : (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) = N3.frac (17112421451975386129849) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G008082P04LogY ^ 2) = (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogY) := pow_two q11EdgeS004G008082P04LogY
  have hBridge38 : (q11EdgeS004G008082P04LogY ^ 2) = N3.frac (17112421451975386129849) (1513702268219255723320761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1513702268219255723320761 - (17112421451975386129849 : Int) * 1) * (1513702268219255723320761 : Int) = (1496589846767280337190912 : Int) * 1 * 1513702268219255723320761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2)) = N3.frac (1496589846767280337190912) (1513702268219255723320761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (14800043812884292524045086499168971995782331666634446844029140974558130166929248951985929045330548174255768391425446213660026380931650867480932603874763492709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1513702268219255723320761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14632729148335549139835618101553433048118025889828788079959519004254636646890044281029359741800574745682440735535109702378325214797417944462862889363678691328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1496589846767280337190912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * 1513702268219255723320761 * (14632729148335549139835618101553433048118025889828788079959519004254636646890044281029359741800574745682440735535109702378325214797417944462862889363678691328 : Int) = (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * 14800043812884292524045086499168971995782331666634446844029140974558130166929248951985929045330548174255768391425446213660026380931650867480932603874763492709 * (1496589846767280337190912 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))) = N3.frac (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493) (14632729148335549139835618101553433048118025889828788079959519004254636646890044281029359741800574745682440735535109702378325214797417944462862889363678691328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14632729148335549139835618101553433048118025889828788079959519004254636646890044281029359741800574745682440735535109702378325214797417944462862889363678691328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * (7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 : Int) = (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * 1 * 14632729148335549139835618101553433048118025889828788079959519004254636646890044281029359741800574745682440735535109702378325214797417944462862889363678691328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2)))) = N3.frac (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493) (7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G008082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G008082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G008082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1361140536363 : Int) * 549755813888 - (680570268181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G008082P04LogUp - q11EdgeS004G008082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1361140536362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (680570268181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1361140536362 : Int) = (1 : Int) * 1099511627776 * (680570268181 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G008082P04LogUp - q11EdgeS004G008082P04LogDown) / q11EdgeS004G008082P04LogDown) = N3.frac (1) (1361140536362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12754189323350618631212238167449324460636454603744552892855395232688068911360253946865013336161455212359145839621336019627038016761544 : Int) * 7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 - (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * 59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755) * (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) = (85895056102653163023664317890728170903273106433817098505016733097795893714988503091258892824858016538266153917304633621932502108289939736691081381256780144461 : Int) * 59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 * 7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) = N3.frac (85895056102653163023664317890728170903273106433817098505016733097795893714988503091258892824858016538266153917304633621932502108289939736691081381256780144461) (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G008082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((85895056102653163023664317890728170903273106433817098505016733097795893714988503091258892824858016538266153917304633621932502108289939736691081381256780144461 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520) * (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 : Int) = (34791709643551954542674541116602811485876753619814935199602406480571402807061001696199834997038780636517681802101970989518552584574441107309934568552217826189932570235083709 : Int) * 402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogK : Rat) * L2.lo)) = N3.frac (34791709643551954542674541116602811485876753619814935199602406480571402807061001696199834997038780636517681802101970989518552584574441107309934568552217826189932570235083709) (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12754189323350618631212238167449324460636454603744552892855395232688068911360253946865013336161455212359145839621336019627038016761544 : Int) * 7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 + (3284918053108953191991651577147520813039762852367884637441701703694564226132793392039275075655237224799509133767046786027355669842446680301915493 : Int) * 59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755) * (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) = (85895056103014504009506302741847252576759333723251472418777200407914480902394905156133500097982336796588230012032579626646877254752948860373750516089990848691 : Int) * 59750661731021321133991766363802042857098057330028892417825463836262645165959603281712843435803991961246308391887582465682889185672755 * 7316364574167774569917809050776716524059012944914394039979759502127318323445022140514679870900287372841220367767554851189162607398708972231431444681839345664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) = N3.frac (85895056103014504009506302741847252576759333723251472418777200407914480902394905156133500097982336796588230012032579626646877254752948860373750516089990848691) (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1361140536362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((85895056103014504009506302741847252576759333723251472418777200407914480902394905156133500097982336796588230012032579626646877254752948860373750516089990848691 : Int) * 1361140536362 + (1 : Int) * 402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520) * (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) = (85895056103310138472538860553884740504335938332608661413244843869677932372668826287485594932794345556496008288955228989270235675948148791539614066854660841651 : Int) * 402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 * 1361140536362 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogUp - q11EdgeS004G008082P04LogDown) / q11EdgeS004G008082P04LogDown)) = N3.frac (85895056103310138472538860553884740504335938332608661413244843869677932372668826287485594932794345556496008288955228989270235675948148791539614066854660841651) (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G008082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85895056103310138472538860553884740504335938332608661413244843869677932372668826287485594932794345556496008288955228989270235675948148791539614066854660841651 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520) * (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 : Int) = (34791709643614608603923028848034371735435041373548024867595127702862617781452863608816918033053891151726704492355239343251996864043494811730399716429416015988547904694150211 : Int) * 402400051579227601345479497792719408823245711970291672198886772617002507789476217728307392899515805506267120227215516815403943406928993472728729457501164011520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogUp - q11EdgeS004G008082P04LogDown) / q11EdgeS004G008082P04LogDown)) + ((q11EdgeS004G008082P04LogK : Rat) * L2.hi)) = N3.frac (34791709643614608603923028848034371735435041373548024867595127702862617781452863608816918033053891151726704492355239343251996864043494811730399716429416015988547904694150211) (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (996821697031 : Int) * 38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 ≤ (34791709643551954542674541116602811485876753619814935199602406480571402807061001696199834997038780636517681802101970989518552584574441107309934568552217826189932570235083709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30239303970207642325823821796125938916069413314615425304888913016607720391733997798599803100188751966397617688409669373768678173982217945537887695467692442856335866209501184 rfl
  have hInt114 : (34791709643551954542674541116602811485876753619814935199602406480571402807061001696199834997038780636517681802101970989518552584574441107309934568552217826189932570235083709 : Int) * 1099511627776 < ((996821697031 : Int)+1) * 38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8136555440958320021729383483483684880703134595149024024381142050168794404473069474378730921142635124883044869880384643813637595874139006435906236255059557143664133790498815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogK : Rat) * L2.lo))) = N3.frac (996821697031) 1099511627776 := root129_rdn_cert (996821697031 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((996821697034 : Int)-1) * 38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 < (34791709643614608603923028848034371735435041373548024867595127702862617781452863608816918033053891151726704492355239343251996864043494811730399716429416015988547904694150211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22376454017977666035397739968156444421000358983530844287542915681396938028345504366572930167532520826326029889436647868618742199977905511125032451658332464819209921663860735 rfl
  have hInt118 : (34791709643614608603923028848034371735435041373548024867595127702862617781452863608816918033053891151726704492355239343251996864043494811730399716429416015988547904694150211 : Int) * 1099511627776 ≤ (996821697034 : Int) * 38375859411165962347553205279609623796772547909764449329270055066776514796207067272978534021331387091280662558290054017582315769856356951973793931722752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15999405393188296312155465311453179375772188926233605041727139385379576767861562906405603853798866264954632668853406148963573569878451440848761480064419535180790078336139264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogUp - q11EdgeS004G008082P04LogDown) / q11EdgeS004G008082P04LogDown)) + ((q11EdgeS004G008082P04LogK : Rat) * L2.hi))) = N3.frac (996821697034) 1099511627776 := root129_rup_cert (996821697034 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G008082P04LogPositive.lo = N3.frac (996821697031) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G008082P04LogPositive.hi = N3.frac (498410848517) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (996821697031 : Int) * 1099511627776 = (996821697031 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogK : Rat) * L2.lo))) = q11EdgeS004G008082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (996821697034 : Int) * 549755813888 = (498410848517 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P04LogY * q11EdgeS004G008082P04LogP6) / ((1 : Rat) - (q11EdgeS004G008082P04LogY ^ 2))))) + ((q11EdgeS004G008082P04LogUp - q11EdgeS004G008082P04LogDown) / q11EdgeS004G008082P04LogDown)) + ((q11EdgeS004G008082P04LogK : Rat) * L2.hi))) = q11EdgeS004G008082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G008082P04LogValue : QI := ⟨((996821697031 : Rat) / 1099511627776), ((498410848517 : Rat) / 549755813888)⟩
theorem q11EdgeS004G008082P04LogValue_exact : logI q11EdgeS004G008082P04LogArgument = q11EdgeS004G008082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P04LogArgument q11EdgeS004G008082P04LogK q11EdgeS004G008082P04LogPositive q11EdgeS004G008082P04LogValue q11EdgeS004G008082P04LogK_exact q11EdgeS004G008082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P04LogArgument = N3.frac (18088368750461155645656351859976308383641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (18088368750461155645656351859976308383641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18088368750461155645656351859976308383640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P04LogPositive.lo = N3.frac (996821697031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G008082P04LogPositive.hi = N3.frac (498410848517) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G008082P04LogValue.lo = N3.frac (996821697031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G008082P04LogValue.hi = N3.frac (498410848517) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (996821697031 : Int) * 1099511627776 = (996821697031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G008082P04LogPositive.lo = q11EdgeS004G008082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (498410848517 : Int) * 549755813888 = (498410848517 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G008082P04LogPositive.hi = q11EdgeS004G008082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P04AtanMagnitude : Rat := ((122790838861712280379 : Rat) / 54870562618750000000)
def q11EdgeS004G008082P04AtanReduced : Rat := ((54870562618750000000 : Rat) / 122790838861712280379)
def q11EdgeS004G008082P04AtanRatio : Rat := ((-13049713624212280379 : Rat) / 300452240342174560758)
def q11EdgeS004G008082P04AtanDown : Rat := ((-23877858013 : Rat) / 549755813888)
def q11EdgeS004G008082P04AtanUp : Rat := ((-47755716025 : Rat) / 1099511627776)
def q11EdgeS004G008082P04AtanIndex : Nat := 2
theorem q11EdgeS004G008082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P04AtanArgument = q11EdgeS004G008082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P04AtanArgument = N3.frac (122790838861712280379) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (122790838861712280379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122790838861712280379 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P04AtanMagnitude = N3.frac (122790838861712280379) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122790838861712280379 : Int) * 54870562618750000000 = (122790838861712280379 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082P04AtanArgument = q11EdgeS004G008082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P04AtanMagnitude = q11EdgeS004G008082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P04AtanMagnitude = N3.frac (122790838861712280379) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (122790838861712280379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67920276242962280378 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (122790838861712280379 : Int) = (54870562618750000000 : Int) * 1 * (122790838861712280379 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P04AtanMagnitude) = N3.frac (54870562618750000000) (122790838861712280379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P04AtanReduced = N3.frac (54870562618750000000) (122790838861712280379) := rfl
  have hInt14 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 122790838861712280379 = (54870562618750000000 : Int) * 122790838861712280379 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P04AtanMagnitude) = q11EdgeS004G008082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P04AtanIndex_exact : atIdx q11EdgeS004G008082P04AtanReduced = q11EdgeS004G008082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P04AtanReduced = N3.frac (54870562618750000000) (122790838861712280379) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (122790838861712280379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122790838861712280378 rfl
  have hInt12 : (1 : Int) * 122790838861712280379 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316173662088287719621 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (122790838861712280379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122790838861712280378 rfl
  have hInt24 : (3 : Int) * 122790838861712280379 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70591984364863158863 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (122790838861712280379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122790838861712280378 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (54870562618750000000 : Int) * 8 < (5 : Int) * 122790838861712280379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174989693358561401894 rfl
  have hBridge37 : q11EdgeS004G008082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G008082P04AtanIndex]
theorem q11EdgeS004G008082P04AtanRatio_exact : (q11EdgeS004G008082P04AtanReduced - (q11EdgeS004G008082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P04AtanReduced * ((q11EdgeS004G008082P04AtanIndex : Rat) / 4)) = q11EdgeS004G008082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P04AtanReduced = N3.frac (54870562618750000000) (122790838861712280379) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G008082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245581677723424560758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 2 - (1 : Int) * 122790838861712280379) * (245581677723424560758 : Int) = (-13049713624212280379 : Int) * 122790838861712280379 * 2 := rfl
  have hBridge16 : (q11EdgeS004G008082P04AtanReduced - ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13049713624212280379) (245581677723424560758) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (122790838861712280379 : Int) = (27435281309375000000 : Int) * 122790838861712280379 * 2 := rfl
  have hBridge22 : (q11EdgeS004G008082P04AtanReduced * ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (27435281309375000000) (122790838861712280379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 122790838861712280379 + (27435281309375000000 : Int) * 1) * (122790838861712280379 : Int) = (150226120171087280379 : Int) * 1 * 122790838861712280379 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P04AtanReduced * ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (150226120171087280379) (122790838861712280379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245581677723424560758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (122790838861712280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300452240342174560758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150226120171087280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-13049713624212280379 : Int) * 122790838861712280379 * (300452240342174560758 : Int) = (-13049713624212280379 : Int) * 245581677723424560758 * (150226120171087280379 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P04AtanReduced - ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P04AtanReduced * ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-13049713624212280379) (300452240342174560758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P04AtanRatio = N3.frac (-13049713624212280379) (300452240342174560758) := rfl
  have hInt35 : (300452240342174560758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (300452240342174560758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-13049713624212280379 : Int) * 300452240342174560758 = (-13049713624212280379 : Int) * 300452240342174560758 := rfl
  have hBridge38 : ((q11EdgeS004G008082P04AtanReduced - ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P04AtanReduced * ((q11EdgeS004G008082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P04AtanDown_exact : rdn q11EdgeS004G008082P04AtanRatio = q11EdgeS004G008082P04AtanDown := by
  have hBridge1 : q11EdgeS004G008082P04AtanRatio = N3.frac (-13049713624212280379) (300452240342174560758) := rfl
  have hInt2 : 0 < (300452240342174560758 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-47755716026 : Int) * 300452240342174560758 ≤ (-13049713624212280379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188100629597135100604 rfl
  have hInt4 : (-13049713624212280379 : Int) * 1099511627776 < ((-47755716026 : Int)+1) * 300452240342174560758 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112351610745039460153 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P04AtanRatio) = N3.frac (-47755716026) 1099511627776 := root129_rdn_cert (-47755716026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47755716026 : Int) * 549755813888 = (-23877858013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P04AtanRatio) = q11EdgeS004G008082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P04AtanUp_exact : rup q11EdgeS004G008082P04AtanRatio = q11EdgeS004G008082P04AtanUp := by
  have hBridge1 : q11EdgeS004G008082P04AtanRatio = N3.frac (-13049713624212280379) (300452240342174560758) := rfl
  have hInt2 : 0 < (300452240342174560758 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-47755716025 : Int)-1) * 300452240342174560758 < (-13049713624212280379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188100629597135100603 rfl
  have hInt4 : (-13049713624212280379 : Int) * 1099511627776 ≤ (-47755716025 : Int) * 300452240342174560758 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112351610745039460154 rfl
  have hBridge5 : (rup q11EdgeS004G008082P04AtanRatio) = N3.frac (-47755716025) 1099511627776 := root129_rup_cert (-47755716025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P04AtanUp = N3.frac (-47755716025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47755716025 : Int) * 1099511627776 = (-47755716025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P04AtanRatio) = q11EdgeS004G008082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P04AtanH0 : Rat := ((8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G008082P04AtanH1 : Rat := ((9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G008082P04AtanH2 : Rat := ((19105899094857428987468257947128358101673876400944911967198592747633253437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G008082P04AtanH3 : Rat := ((9029793382334084888047323849951079834417672589935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G008082P04AtanH4 : Rat := ((3319414635010629335668463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G008082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P04AtanP1 : Rat := ((570152103288988308169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G008082P04AtanP2 : Rat := ((325073420884857192373449101072380912132561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G008082P04AtanP3 : Rat := ((185341294640847867018621717315051957623579112335700849247190809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G008082P04AtanP4 : Rat := ((105672728965783508255842283858072171298428751677042690593592792996463516168836418721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G008082P04AtanP5 : Rat := ((60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G008082P04AtanP6 : Rat := ((34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G008082P04AtanH6_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 6 0 = q11EdgeS004G008082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P04AtanH5_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 5 1 = q11EdgeS004G008082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-570152103288988308169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH6)) = q11EdgeS004G008082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P04AtanDown ^ 2) 5 0 q11EdgeS004G008082P04AtanH6 q11EdgeS004G008082P04AtanH5 q11EdgeS004G008082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b6712e0c24b30e87 : q11EdgeS004G008082P04AtanH4 = N3.frac (3319414635010629335668463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanH4_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 4 2 = q11EdgeS004G008082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH4 = N3.frac (3319414635010629335668463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b6712e0c24b30e87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-570152103288988308169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-570152103288988308169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH5) = N3.frac (-570152103288988308169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-570152103288988308169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319414635010629335668463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH5)) = N3.frac (3319414635010629335668463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319414635010629335668463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319414635010629335668463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH5)) = q11EdgeS004G008082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P04AtanDown ^ 2) 4 1 q11EdgeS004G008082P04AtanH5 q11EdgeS004G008082P04AtanH4 q11EdgeS004G008082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a69a0ded5ce6adb : q11EdgeS004G008082P04AtanH3 = N3.frac (9029793382334084888047323849951079834417672589935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanH3_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 3 3 = q11EdgeS004G008082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH3 = N3.frac (9029793382334084888047323849951079834417672589935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a69a0ded5ce6adb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P04AtanH4 = N3.frac (3319414635010629335668463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b6712e0c24b30e87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-570152103288988308169 : Int) * (3319414635010629335668463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1892571235839559762568007497274478529058574247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH4) = N3.frac (-1892571235839559762568007497274478529058574247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1892571235839559762568007497274478529058574247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029793382334084888047323849951079834417672589935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH4)) = N3.frac (9029793382334084888047323849951079834417672589935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029793382334084888047323849951079834417672589935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029793382334084888047323849951079834417672589935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH4)) = q11EdgeS004G008082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P04AtanDown ^ 2) 3 2 q11EdgeS004G008082P04AtanH4 q11EdgeS004G008082P04AtanH3 q11EdgeS004G008082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e27448814095771 : q11EdgeS004G008082P04AtanH2 = N3.frac (19105899094857428987468257947128358101673876400944911967198592747633253437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanH2_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 2 4 = q11EdgeS004G008082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH2 = N3.frac (19105899094857428987468257947128358101673876400944911967198592747633253437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e27448814095771
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P04AtanH3 = N3.frac (9029793382334084888047323849951079834417672589935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a69a0ded5ce6adb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-570152103288988308169 : Int) * (9029793382334084888047323849951079834417672589935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5148355689202766260177060620711290504119533982279912742384880147679015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH3) = N3.frac (-5148355689202766260177060620711290504119533982279912742384880147679015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5148355689202766260177060620711290504119533982279912742384880147679015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19105899094857428987468257947128358101673876400944911967198592747633253437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH3)) = N3.frac (19105899094857428987468257947128358101673876400944911967198592747633253437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19105899094857428987468257947128358101673876400944911967198592747633253437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19105899094857428987468257947128358101673876400944911967198592747633253437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH3)) = q11EdgeS004G008082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P04AtanDown ^ 2) 2 3 q11EdgeS004G008082P04AtanH3 q11EdgeS004G008082P04AtanH2 q11EdgeS004G008082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77e5b715d3620ffa : q11EdgeS004G008082P04AtanH1 = N3.frac (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanH1_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 1 5 = q11EdgeS004G008082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH1 = N3.frac (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_77e5b715d3620ffa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P04AtanH2 = N3.frac (19105899094857428987468257947128358101673876400944911967198592747633253437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e27448814095771
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-570152103288988308169 : Int) * (19105899094857428987468257947128358101673876400944911967198592747633253437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10893268554160141077848664765651206749336761709846330773341229496073010660413695100643834426853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH2) = N3.frac (-10893268554160141077848664765651206749336761709846330773341229496073010660413695100643834426853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10893268554160141077848664765651206749336761709846330773341229496073010660413695100643834426853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH2)) = N3.frac (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH2)) = q11EdgeS004G008082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P04AtanDown ^ 2) 1 4 q11EdgeS004G008082P04AtanH2 q11EdgeS004G008082P04AtanH1 q11EdgeS004G008082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b263978ba48e68cf : q11EdgeS004G008082P04AtanH0 = N3.frac (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanH0_exact : hsum (-q11EdgeS004G008082P04AtanDown ^ 2) 0 6 = q11EdgeS004G008082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge8 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (-570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P04AtanH0 = N3.frac (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b263978ba48e68cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P04AtanH1 = N3.frac (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_77e5b715d3620ffa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-570152103288988308169 : Int) * (9626079491167133394727815673616507747805834032516458158636162899545582392763960661448267143744027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5488329468315935455938291477868746623690605573056717500222850065938833278355707508316652397019065190926117295129056563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH1) = N3.frac (-5488329468315935455938291477868746623690605573056717500222850065938833278355707508316652397019065190926117295129056563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5488329468315935455938291477868746623690605573056717500222850065938833278355707508316652397019065190926117295129056563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH1)) = N3.frac (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P04AtanDown ^ 2)) * q11EdgeS004G008082P04AtanH1)) = q11EdgeS004G008082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P04AtanDown ^ 2) 0 5 q11EdgeS004G008082P04AtanH1 q11EdgeS004G008082P04AtanH0 q11EdgeS004G008082P04AtanH1_exact hBridge33
theorem q11EdgeS004G008082P04AtanP0_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d75959d1a5e30ef : q11EdgeS004G008082P04AtanP1 = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanP1_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP1 = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d75959d1a5e30ef
  have hBridge2 : q11EdgeS004G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge10 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (570152103288988308169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04AtanP0 * (q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570152103288988308169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (570152103288988308169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P04AtanP0 * (q11EdgeS004G008082P04AtanDown ^ 2)) = q11EdgeS004G008082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04AtanDown ^ 2) 0 q11EdgeS004G008082P04AtanP0 q11EdgeS004G008082P04AtanP1 q11EdgeS004G008082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c161c4197253c953 : q11EdgeS004G008082P04AtanP2 = N3.frac (325073420884857192373449101072380912132561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanP2_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP2 = N3.frac (325073420884857192373449101072380912132561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c161c4197253c953
  have hBridge2 : q11EdgeS004G008082P04AtanP1 = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d75959d1a5e30ef
  have hBridge3 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge10 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570152103288988308169 : Int) * (570152103288988308169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (325073420884857192373449101072380912132561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04AtanP1 * (q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (325073420884857192373449101072380912132561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325073420884857192373449101072380912132561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (325073420884857192373449101072380912132561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P04AtanP1 * (q11EdgeS004G008082P04AtanDown ^ 2)) = q11EdgeS004G008082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04AtanDown ^ 2) 1 q11EdgeS004G008082P04AtanP1 q11EdgeS004G008082P04AtanP2 q11EdgeS004G008082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8425ae6c4477237c : q11EdgeS004G008082P04AtanP3 = N3.frac (185341294640847867018621717315051957623579112335700849247190809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanP3_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP3 = N3.frac (185341294640847867018621717315051957623579112335700849247190809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8425ae6c4477237c
  have hBridge2 : q11EdgeS004G008082P04AtanP2 = N3.frac (325073420884857192373449101072380912132561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c161c4197253c953
  have hBridge3 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge10 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325073420884857192373449101072380912132561 : Int) * (570152103288988308169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (185341294640847867018621717315051957623579112335700849247190809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04AtanP2 * (q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (185341294640847867018621717315051957623579112335700849247190809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185341294640847867018621717315051957623579112335700849247190809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (185341294640847867018621717315051957623579112335700849247190809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P04AtanP2 * (q11EdgeS004G008082P04AtanDown ^ 2)) = q11EdgeS004G008082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04AtanDown ^ 2) 2 q11EdgeS004G008082P04AtanP2 q11EdgeS004G008082P04AtanP3 q11EdgeS004G008082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26fadd1a83cb13a6 : q11EdgeS004G008082P04AtanP4 = N3.frac (105672728965783508255842283858072171298428751677042690593592792996463516168836418721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanP4_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP4 = N3.frac (105672728965783508255842283858072171298428751677042690593592792996463516168836418721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26fadd1a83cb13a6
  have hBridge2 : q11EdgeS004G008082P04AtanP3 = N3.frac (185341294640847867018621717315051957623579112335700849247190809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8425ae6c4477237c
  have hBridge3 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge10 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185341294640847867018621717315051957623579112335700849247190809 : Int) * (570152103288988308169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (105672728965783508255842283858072171298428751677042690593592792996463516168836418721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04AtanP3 * (q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (105672728965783508255842283858072171298428751677042690593592792996463516168836418721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105672728965783508255842283858072171298428751677042690593592792996463516168836418721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (105672728965783508255842283858072171298428751677042690593592792996463516168836418721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P04AtanP3 * (q11EdgeS004G008082P04AtanDown ^ 2)) = q11EdgeS004G008082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04AtanDown ^ 2) 3 q11EdgeS004G008082P04AtanP3 q11EdgeS004G008082P04AtanP4 q11EdgeS004G008082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc85661bd0a5dc51 : q11EdgeS004G008082P04AtanP5 = N3.frac (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanP5_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP5 = N3.frac (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc85661bd0a5dc51
  have hBridge2 : q11EdgeS004G008082P04AtanP4 = N3.frac (105672728965783508255842283858072171298428751677042690593592792996463516168836418721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26fadd1a83cb13a6
  have hBridge3 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge10 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105672728965783508255842283858072171298428751677042690593592792996463516168836418721 : Int) * (570152103288988308169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04AtanP4 * (q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P04AtanP4 * (q11EdgeS004G008082P04AtanDown ^ 2)) = q11EdgeS004G008082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04AtanDown ^ 2) 4 q11EdgeS004G008082P04AtanP4 q11EdgeS004G008082P04AtanP5 q11EdgeS004G008082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_54bd114fc91591db : q11EdgeS004G008082P04AtanP6 = N3.frac (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanP6_exact : (q11EdgeS004G008082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P04AtanP6 = N3.frac (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_54bd114fc91591db
  have hBridge2 : q11EdgeS004G008082P04AtanP5 = N3.frac (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc85661bd0a5dc51
  have hBridge3 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23877858013 : Int) * (-23877858013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (570152103288988308169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P04AtanDown ^ 2) = (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanDown) := pow_two q11EdgeS004G008082P04AtanDown
  have hBridge10 : (q11EdgeS004G008082P04AtanDown ^ 2) = N3.frac (570152103288988308169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60249528680128665438209397318380107613812728261763951817850437884407456905796010734531733470494668831849 : Int) * (570152103288988308169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P04AtanP5 * (q11EdgeS004G008082P04AtanDown ^ 2)) = N3.frac (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P04AtanP5 * (q11EdgeS004G008082P04AtanDown ^ 2)) = q11EdgeS004G008082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P04AtanDown ^ 2) 5 q11EdgeS004G008082P04AtanP5 q11EdgeS004G008082P04AtanP6 q11EdgeS004G008082P04AtanP5_exact hBridge19
def q11EdgeS004G008082P04AtanSeries : QI := ⟨((-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437 : Rat) / (45045 * 2 ^ 507)), ((-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G008082P04AtanShifted : QI := ⟨((756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G008082P04AtanPositive : QI := ⟨((414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103 : Rat) / (859165191650390625 * 2 ^ 507)), ((2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G008082P04AtanValue : QI := ⟨((158131076109 : Rat) / 137438953472), ((632524304437 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_39cfab3a3c83a2ae : q11EdgeS004G008082P04AtanSeries.lo = N3.frac (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e70a44ac857cfd8d : q11EdgeS004G008082P04AtanSeries.hi = N3.frac (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanSeries_exact : atser q11EdgeS004G008082P04AtanRatio = q11EdgeS004G008082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P04AtanRatio q11EdgeS004G008082P04AtanDown q11EdgeS004G008082P04AtanUp q11EdgeS004G008082P04AtanH0 q11EdgeS004G008082P04AtanP6 q11EdgeS004G008082P04AtanSeries
    q11EdgeS004G008082P04AtanDown_exact q11EdgeS004G008082P04AtanUp_exact q11EdgeS004G008082P04AtanH0_exact q11EdgeS004G008082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P04AtanDown = N3.frac (-23877858013) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082P04AtanUp = N3.frac (-47755716025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P04AtanH0 = N3.frac (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b263978ba48e68cf
  have hBridge7 : q11EdgeS004G008082P04AtanP6 = N3.frac (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_54bd114fc91591db
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23877858013 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23877858012 rfl
  have hBridge11 : q11EdgeS004G008082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-23877858013 : Int) * (8732300564644123774659061641129979050790792375045360735583990695259592426768865717678911032286259827314351705835310459597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-208508633009412115366106681350716400652447055699096168078639766457321700142637075975800381553390570927437989149079886716030939200761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanH0) = N3.frac (-208508633009412115366106681350716400652447055699096168078639766457321700142637075975800381553390570927437989149079886716030939200761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082P04AtanDown) = N3.frac (23877858013) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23877858013) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23877858013 : Int) * (34351395499145582271428531029664935649177431613592147574503396706738012562212202965557607310839712526848345953696978054074481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) = N3.frac (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) / (13 : Rat)) = N3.frac (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-208508633009412115366106681350716400652447055699096168078639766457321700142637075975800381553390570927437989149079886716030939200761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanH0) - (((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) / (13 : Rat))) = N3.frac (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-208508633009412115366106681350716400652447055699096168078639766457321700142637075975800381553390570927437989149079886716030939200761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (820237744277005476293380490603504024395840692313370780675734445549702064350313311587522076740241411517822255066279514402367493444666253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-819232277687295759393214140138990058243339873060723850847845765961765433299196154043472404091788251820389630752490169632778632841145871080848794112195883147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanH0) + (((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) / (13 : Rat))) = N3.frac (-819232277687295759393214140138990058243339873060723850847845765961765433299196154043472404091788251820389630752490169632778632841145871080848794112195883147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-47755716025 : Int) * 549755813888 - (-23877858013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G008082P04AtanUp - q11EdgeS004G008082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-819232277687295759393214140138990058243339873060723850847845765961765433299196154043472404091788251820389630752490169632778632841145871080848794112195883147 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanH0) + (((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P04AtanUp - q11EdgeS004G008082P04AtanDown)) = N3.frac (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082P04AtanSeries.lo = N3.frac (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39cfab3a3c83a2ae
  have hBridge53 : q11EdgeS004G008082P04AtanSeries.hi = N3.frac (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e70a44ac857cfd8d
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanH0) - (((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) / (13 : Rat))) = q11EdgeS004G008082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082P04AtanDown * q11EdgeS004G008082P04AtanH0) + (((-q11EdgeS004G008082P04AtanDown) * q11EdgeS004G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P04AtanUp - q11EdgeS004G008082P04AtanDown)) = q11EdgeS004G008082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_28bed6b6bcfef0b2 : q11EdgeS004G008082P04AtanShifted.lo = N3.frac (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a92c132191791659 : q11EdgeS004G008082P04AtanShifted.hi = N3.frac (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanShifted_exact : atanS q11EdgeS004G008082P04AtanReduced = q11EdgeS004G008082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P04AtanReduced q11EdgeS004G008082P04AtanRatio q11EdgeS004G008082P04AtanIndex q11EdgeS004G008082P04AtanSeries q11EdgeS004G008082P04AtanShifted
    q11EdgeS004G008082P04AtanIndex_exact q11EdgeS004G008082P04AtanRatio_exact q11EdgeS004G008082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P04AtanSeries.lo = N3.frac (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39cfab3a3c83a2ae
  have hBridge9 : q11EdgeS004G008082P04AtanSeries.hi = N3.frac (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e70a44ac857cfd8d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-819232277687295765077461707978638008956466672943006739911021763693424943382035861702907710039459501121917622562363151451286860450462905889255523683733016437 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G008082P04AtanSeries.lo) = N3.frac (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-819232277670130334167508101312991029042163948226440940284327256990763147502525637689085643550001241516129987705505989443281103382121767801494113837339701387 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G008082P04AtanSeries.hi) = N3.frac (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P04AtanShifted.lo = N3.frac (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28bed6b6bcfef0b2
  have hBridge21 : q11EdgeS004G008082P04AtanShifted.hi = N3.frac (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a92c132191791659
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G008082P04AtanSeries.lo) = q11EdgeS004G008082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G008082P04AtanSeries.hi) = q11EdgeS004G008082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_752946be09345252 : q11EdgeS004G008082P04AtanPositive.lo = N3.frac (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_623c4485b9cd7cd3 : q11EdgeS004G008082P04AtanPositive.hi = N3.frac (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P04AtanPositive_exact : atanP q11EdgeS004G008082P04AtanMagnitude = q11EdgeS004G008082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P04AtanMagnitude q11EdgeS004G008082P04AtanReduced q11EdgeS004G008082P04AtanShifted q11EdgeS004G008082P04AtanPositive
    q11EdgeS004G008082P04AtanReduced_exact q11EdgeS004G008082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P04AtanMagnitude = N3.frac (122790838861712280379) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (122790838861712280379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67920276242962280378 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P04AtanShifted.lo = N3.frac (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28bed6b6bcfef0b2
  have hBridge24 : q11EdgeS004G008082P04AtanShifted.hi = N3.frac (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a92c132191791659
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (151280595969106261110581318471047232424665007441399348692707282931094552022428297452159110526049520269208021797941882384067476938193099612965195321966347420009344488960993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P04AtanShifted.hi) = N3.frac (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (756402979843894282492219795089512910889008213882512252333224531420871257014595729389898638063500272018709386350207252118745506422130768026871311012345687522920108876381339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P04AtanShifted.lo) = N3.frac (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P04AtanPositive.lo = N3.frac (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_752946be09345252
  have hBridge46 : q11EdgeS004G008082P04AtanPositive.hi = N3.frac (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_623c4485b9cd7cd3
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P04AtanShifted.hi) = q11EdgeS004G008082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P04AtanShifted.lo) = q11EdgeS004G008082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P04AtanValue_exact : atanI q11EdgeS004G008082P04AtanArgument = q11EdgeS004G008082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P04AtanArgument q11EdgeS004G008082P04AtanMagnitude q11EdgeS004G008082P04AtanPositive q11EdgeS004G008082P04AtanValue
    q11EdgeS004G008082P04AtanMagnitude_exact q11EdgeS004G008082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P04AtanArgument = N3.frac (122790838861712280379) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (122790838861712280379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122790838861712280379 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P04AtanPositive.lo = N3.frac (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_752946be09345252
  have hBridge10 : q11EdgeS004G008082P04AtanPositive.hi = N3.frac (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_623c4485b9cd7cd3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1265048608872 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180285803305622458707680897285784708095818155238221638648021801039990952286331942398744679081696461001024830450242800874731005148384152072745242737503673553964986875772928 rfl
  have hInt13 : (414182611512839464718836860920197847090213723367485577036974902778686140218409145238480683118967260772947174149271327928682259767366765997559799111105306489743705309187103 : Int) * 1099511627776 < ((1265048608872 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179699255123776248652534263587260223084842589302818042607532055590600714850017094038552443254290728351664844077408428125782157256668112405006670165971526446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P04AtanPositive.lo) = N3.frac (1265048608872) 1099511627776 := root129_rdn_cert (1265048608872 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1265048608874 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 901429624438902790103472724201901577209017171343017475833648628843394181631754488464316993894234701130117795055391125850940336478745189142912192225658416577758799956279295 rfl
  have hInt17 : (2070913057565834346663870728327447454369390819183738499594702915741558196220980330479065121839992359102999021444258479178820418968859840750766490213138888637788937936946021 : Int) * 1099511627776 ≤ (1265048608874 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 898495667708090746697603080163323078694286551362180930444120654309564154049990693722168617785701245633330577582865019151625475546516133245847372291717583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G008082P04AtanPositive.hi) = N3.frac (1265048608874) 1099511627776 := root129_rup_cert (1265048608874 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P04AtanValue.lo = N3.frac (158131076109) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G008082P04AtanValue.hi = N3.frac (632524304437) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265048608872 : Int) * 137438953472 = (158131076109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P04AtanPositive.lo) = q11EdgeS004G008082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1265048608874 : Int) * 549755813888 = (632524304437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P04AtanPositive.hi) = q11EdgeS004G008082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P04 : EV := ⟨⟨((-12856977213 : Rat) / 274877906944), ((-3214244303 : Rat) / 68719476736)⟩, ⟨((996821697031 : Rat) / 2199023255552), ((498410848517 : Rat) / 1099511627776)⟩, ⟨((158131076109 : Rat) / 137438953472), ((632524304437 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G008082P04AtU_exact : edge q11EdgeS004G008082P04U q11EdgeS004G008082Y = q11EdgeS004G008082P04 := by
  refine q11Edge082_exact q11EdgeS004G008082P04U q11EdgeS004G008082Y q11EdgeS004G008082P04LogArgument q11EdgeS004G008082P04AtanArgument q11EdgeS004G008082P04LogValue q11EdgeS004G008082P04AtanValue q11EdgeS004G008082P04
    q11EdgeS004G008082P04LogArgument_exact q11EdgeS004G008082P04AtanArgument_exact q11EdgeS004G008082P04LogValue_exact q11EdgeS004G008082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P04U = N3.frac (122790838861712280379) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (122790838861712280379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122790838861712280379 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P04LogValue.lo = N3.frac (996821697031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G008082P04LogValue.hi = N3.frac (498410848517) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (996821697031 : Int) * (2199023255552 : Int) = (996821697031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) = N3.frac (996821697031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (498410848517 : Int) * (1099511627776 : Int) = (498410848517 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) = N3.frac (498410848517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P04AtanValue.lo = N3.frac (158131076109) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G008082P04AtanValue.hi = N3.frac (632524304437) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((996821697031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1202201558521 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1202201558521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (122790838861712280379 : Int) * (-1202201558521 : Int) * (187958926163630774578797608960000 : Int) = (-147619337851651477066318728559459 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) - (1 : Rat))) = N3.frac (-147619337851651477066318728559459) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (146842911065336542639685632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (158131076109 : Int) * (146842911065336542639685632 : Int) = (108459263920115082505546875 : Int) * 17094764749675121 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.lo) = N3.frac (108459263920115082505546875) (146842911065336542639685632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (146842911065336542639685632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-147619337851651477066318728559459 : Int) * 146842911065336542639685632 + (108459263920115082505546875 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (-8791480033904171459218728559459 : Int) * 187958926163630774578797608960000 * 146842911065336542639685632 := rfl
  have hBridge57 : ((q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.lo)) = N3.frac (-8791480033904171459218728559459) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((498410848517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-601100779259 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) - (1 : Rat)) = N3.frac (-601100779259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (122790838861712280379 : Int) * (-601100779259 : Int) * (93979463081815387289398804480000 : Int) = (-73809668925641552274866795859161 : Int) * 85473823748375605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) - (1 : Rat))) = N3.frac (-73809668925641552274866795859161) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (632524304437 : Int) * (587371644261346170558742528 : Int) = (433837055681146212054921875 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.hi) = N3.frac (433837055681146212054921875) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5528203710695022781729341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-73809668925641552274866795859161 : Int) * 587371644261346170558742528 + (433837055681146212054921875 : Int) * 93979463081815387289398804480000) * (5528203710695022781729341440000 : Int) = (-258572942156362255651723285833 : Int) * 93979463081815387289398804480000 * 587371644261346170558742528 := rfl
  have hBridge77 : ((q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.hi)) = N3.frac (-258572942156362255651723285833) (5528203710695022781729341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-51427908852 : Int) * 187958926163630774578797608960000 ≤ (-8791480033904171459218728559459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24822282898376685714553821986816 rfl
  have hInt80 : (-8791480033904171459218728559459 : Int) * 1099511627776 < ((-51427908852 : Int)+1) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163136643265254088864243786973183 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.lo))) = N3.frac (-51427908852) 1099511627776 := root129_rdn_cert (-51427908852 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5528203710695022781729341440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-51427908848 : Int)-1) * 5528203710695022781729341440000 < (-258572942156362255651723285833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3155842830401668419353252462591 rfl
  have hInt84 : (-258572942156362255651723285833 : Int) * 1099511627776 ≤ (-51427908848 : Int) * 5528203710695022781729341440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2372360880293354362376088977408 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.hi))) = N3.frac (-51427908848) 1099511627776 := root129_rup_cert (-51427908848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P04.g.lo = N3.frac (-12856977213) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-51427908852 : Int) * 274877906944 = (-12856977213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.lo))) = q11EdgeS004G008082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P04.g.hi = N3.frac (-3214244303) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-51427908848 : Int) * 68719476736 = (-3214244303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P04AtanValue.hi))) = q11EdgeS004G008082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P04.l.lo = N3.frac (996821697031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996821697031 : Int) * 2199023255552 = (996821697031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.lo) = q11EdgeS004G008082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P04.l.hi = N3.frac (498410848517) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (498410848517 : Int) * 1099511627776 = (498410848517 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P04LogValue.hi) = q11EdgeS004G008082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P04.a.lo = N3.frac (158131076109) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (158131076109 : Int) * 137438953472 = (158131076109 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G008082P04AtanValue.lo = q11EdgeS004G008082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P04.a.hi = N3.frac (632524304437) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (632524304437 : Int) * 549755813888 = (632524304437 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G008082P04AtanValue.hi = q11EdgeS004G008082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P04_exact : edge (q11EdgeS004G008082X - pinnedEdge 4) q11EdgeS004G008082Y = q11EdgeS004G008082P04 := by
  rw [q11EdgeS004G008082P04U_exact]
  exact q11EdgeS004G008082P04AtU_exact

end Li2Lean.P0.Q11Data
end
