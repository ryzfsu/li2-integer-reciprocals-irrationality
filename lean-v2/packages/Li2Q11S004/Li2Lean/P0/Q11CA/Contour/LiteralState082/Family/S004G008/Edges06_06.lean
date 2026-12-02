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
def q11EdgeS004G008082P06U : Rat := ((101422382924618379129 : Rat) / 85473823748375605000)
def q11EdgeS004G008082P06LogArgument : Rat := ((13297278400206086617255240079139182798641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082P06AtanArgument : Rat := ((101422382924618379129 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082P06U_exact : q11EdgeS004G008082X - pinnedEdge 6 = q11EdgeS004G008082P06U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (32 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (101422382924618379129 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 6) = N3.frac (101422382924618379129) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P06U = N3.frac (101422382924618379129) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (101422382924618379129 : Int) * 85473823748375605000 = (101422382924618379129 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 6) = q11EdgeS004G008082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P06LogArgument_exact : q11EdgeS004G008082P06U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P06LogArgument := by
  have hBridge1 : q11EdgeS004G008082P06U = N3.frac (101422382924618379129) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101422382924618379129 : Int) * (101422382924618379129 : Int) * (7305774546168377558641876159116025000000 : Int) = (10286499758107921759403677579139182798641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082P06U * q11EdgeS004G008082P06U) = N3.frac (10286499758107921759403677579139182798641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06U ^ 2) = (q11EdgeS004G008082P06U * q11EdgeS004G008082P06U) := pow_two q11EdgeS004G008082P06U
  have hBridge8 : (q11EdgeS004G008082P06U ^ 2) = N3.frac (10286499758107921759403677579139182798641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10286499758107921759403677579139182798641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (13297278400206086617255240079139182798641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P06U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (13297278400206086617255240079139182798641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P06LogArgument = N3.frac (13297278400206086617255240079139182798641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13297278400206086617255240079139182798641 : Int) * 7305774546168377558641876159116025000000 = (13297278400206086617255240079139182798641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P06U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P06AtanArgument_exact : q11EdgeS004G008082P06U / q11EdgeS004G008082Y = q11EdgeS004G008082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P06U = N3.frac (101422382924618379129) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101422382924618379129 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (101422382924618379129 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P06U / q11EdgeS004G008082Y) = N3.frac (101422382924618379129) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P06AtanArgument = N3.frac (101422382924618379129) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101422382924618379129 : Int) * 54870562618750000000 = (101422382924618379129 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P06U / q11EdgeS004G008082Y) = q11EdgeS004G008082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P06LogK : Int := 1
def q11EdgeS004G008082P06LogDown : Rat := ((1000613427529 : Rat) / 1099511627776)
def q11EdgeS004G008082P06LogUp : Rat := ((500306713765 : Rat) / 549755813888)
def q11EdgeS004G008082P06LogY : Rat := ((-98898200247 : Rat) / 2100125055305)
theorem q11EdgeS004G008082P06LogK_exact : logRed q11EdgeS004G008082P06LogArgument = q11EdgeS004G008082P06LogK := by
  have hBridge1 : q11EdgeS004G008082P06LogArgument = N3.frac (13297278400206086617255240079139182798641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3456737994353022654852222534050687733039 : Int) * 13297278400206086617255240079139182798641 + (6291626873647407622890614885819601943996 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P06LogArgument.num = (13297278400206086617255240079139182798641 : Int) ∧ q11EdgeS004G008082P06LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-3456737994353022654852222534050687733039) (6291626873647407622890614885819601943996) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13297278400206086617255240079139182798641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13297278400206086617255240079139182798641 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13297278400206086617255240079139182798641 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (13297278400206086617255240079139182798641 : Int) * 1 * (14611549092336755117283752318232050000000 : Int) = (13297278400206086617255240079139182798641 : Int) * 7305774546168377558641876159116025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P06LogArgument / pow2z (1 : Int)) = N3.frac (13297278400206086617255240079139182798641) (14611549092336755117283752318232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (13297278400206086617255240079139182798641 : Int) * 3 ≤ (4 : Int) * 14611549092336755117283752318232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18554361168728760617369289035510651604077 rfl
  have hBridge42 : (q11EdgeS004G008082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14611549092336755117283752318232050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14611549092336755117283752318232049999999 rfl
  have hInt45 : (2 : Int) * 14611549092336755117283752318232050000000 ≤ (13297278400206086617255240079139182798641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10668737015944749617198215600953448395923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13297278400206086617255240079139182798641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G008082P06LogDown_exact : rdn (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK) = q11EdgeS004G008082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogArgument = N3.frac (13297278400206086617255240079139182798641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14611549092336755117283752318232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13297278400206086617255240079139182798641 : Int) * 1 * (14611549092336755117283752318232050000000 : Int) = (13297278400206086617255240079139182798641 : Int) * 7305774546168377558641876159116025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK) = N3.frac (13297278400206086617255240079139182798641) (14611549092336755117283752318232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14611549092336755117283752318232050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1000613427529 : Int) * 14611549092336755117283752318232050000000 ≤ (13297278400206086617255240079139182798641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9910024589932713071526831716080700652416 rfl
  have hInt18 : (13297278400206086617255240079139182798641 : Int) * 1099511627776 < ((1000613427529 : Int)+1) * 14611549092336755117283752318232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4701524502404042045756920602151349347583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK)) = N3.frac (1000613427529) 1099511627776 := root129_rdn_cert (1000613427529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P06LogDown = N3.frac (1000613427529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1000613427529 : Int) * 1099511627776 = (1000613427529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK)) = q11EdgeS004G008082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P06LogUp_exact : rup (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK) = q11EdgeS004G008082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogArgument = N3.frac (13297278400206086617255240079139182798641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14611549092336755117283752318232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13297278400206086617255240079139182798641 : Int) * 1 * (14611549092336755117283752318232050000000 : Int) = (13297278400206086617255240079139182798641 : Int) * 7305774546168377558641876159116025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK) = N3.frac (13297278400206086617255240079139182798641) (14611549092336755117283752318232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14611549092336755117283752318232050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1000613427530 : Int)-1) * 14611549092336755117283752318232050000000 < (13297278400206086617255240079139182798641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9910024589932713071526831716080700652415 rfl
  have hInt18 : (13297278400206086617255240079139182798641 : Int) * 1099511627776 ≤ (1000613427530 : Int) * 14611549092336755117283752318232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4701524502404042045756920602151349347584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK)) = N3.frac (1000613427530) 1099511627776 := root129_rup_cert (1000613427530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P06LogUp = N3.frac (500306713765) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1000613427530 : Int) * 549755813888 = (500306713765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P06LogArgument / pow2z q11EdgeS004G008082P06LogK)) = q11EdgeS004G008082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P06LogY_exact : logCoordinate q11EdgeS004G008082P06LogDown = q11EdgeS004G008082P06LogY := by
  have hBridge1 : q11EdgeS004G008082P06LogDown = N3.frac (1000613427529) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1000613427529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-98898200247 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P06LogDown - (1 : Rat)) = N3.frac (-98898200247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1000613427529 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2100125055305 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P06LogDown + (1 : Rat)) = N3.frac (2100125055305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98898200247 : Int) * 1099511627776 * (2100125055305 : Int) = (-98898200247 : Int) * 1099511627776 * (2100125055305 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P06LogDown - (1 : Rat)) / (q11EdgeS004G008082P06LogDown + (1 : Rat))) = N3.frac (-98898200247) (2100125055305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P06LogDown = ((q11EdgeS004G008082P06LogDown - (1 : Rat)) / (q11EdgeS004G008082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P06LogDown = N3.frac (-98898200247) (2100125055305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt23 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98898200247 : Int) * 2100125055305 = (-98898200247 : Int) * 2100125055305 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P06LogDown = q11EdgeS004G008082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P06LogH0 : Rat := ((1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684 : Rat) / 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625)
def q11EdgeS004G008082P06LogH1 : Rat := ((378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353 : Rat) / 1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875)
def q11EdgeS004G008082P06LogH2 : Rat := ((17186581561188075252597557669496546134245342610792314936657662344952340064 : Rat) / 85796769872317346833551080021936782497844556312161347372912991269380640625)
def q11EdgeS004G008082P06LogH3 : Rat := ((19486346165328711813717296825872277444120099407397 : Rat) / 136169130737767902510731240720601387421768168054375)
def q11EdgeS004G008082P06LogH4 : Rat := ((4418527764838816708438396 : Rat) / 39694727231278463777787225)
def q11EdgeS004G008082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P06LogP1 : Rat := ((9780854012095710861009 : Rat) / 4410525247919829308643025)
def q11EdgeS004G008082P06LogP2 : Rat := ((95665105205928764061792864605131084116498081 : Rat) / 19452732962538271787247320102943055345966881150625)
def q11EdgeS004G008082P06LogP3 : Rat := ((935686428070966627747764165945942571018329387799250607394406223729 : Rat) / 85796769872317346833551080021936782497844556312161347372912991269380640625)
def q11EdgeS004G008082P06LogP4 : Rat := ((9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561 : Rat) / 378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625)
def q11EdgeS004G008082P06LogP5 : Rat := ((89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049 : Rat) / 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625)
def q11EdgeS004G008082P06LogP6 : Rat := ((875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441 : Rat) / 7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625)
theorem q11EdgeS004G008082P06LogH6_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 6 0 = q11EdgeS004G008082P06LogH6 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P06LogH5_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 5 1 = q11EdgeS004G008082P06LogH5 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9780854012095710861009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4410525247919829308643025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH6)) = q11EdgeS004G008082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 5 0 q11EdgeS004G008082P06LogH6 q11EdgeS004G008082P06LogH5 q11EdgeS004G008082P06LogH6_exact hBridge32
theorem q11EdgeS004G008082P06LogH4_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 4 2 = q11EdgeS004G008082P06LogH4 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH4 = N3.frac (4418527764838816708438396) (39694727231278463777787225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9780854012095710861009 : Int) * (1 : Int) * (4410525247919829308643025 : Int) = (889168546554155532819 : Int) * 4410525247919829308643025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH5) = N3.frac (889168546554155532819) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39694727231278463777787225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4410525247919829308643025 + (889168546554155532819 : Int) * 9) * (39694727231278463777787225 : Int) = (4418527764838816708438396 : Int) * 9 * 4410525247919829308643025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH5)) = N3.frac (4418527764838816708438396) (39694727231278463777787225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39694727231278463777787225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39694727231278463777787225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4418527764838816708438396 : Int) * 39694727231278463777787225 = (4418527764838816708438396 : Int) * 39694727231278463777787225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH5)) = q11EdgeS004G008082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 4 1 q11EdgeS004G008082P06LogH5 q11EdgeS004G008082P06LogH4 q11EdgeS004G008082P06LogH5_exact hBridge32
theorem q11EdgeS004G008082P06LogH3_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 3 3 = q11EdgeS004G008082P06LogH3 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH3 = N3.frac (19486346165328711813717296825872277444120099407397) (136169130737767902510731240720601387421768168054375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P06LogH4 = N3.frac (4418527764838816708438396) (39694727231278463777787225) := rfl
  have hInt19 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39694727231278463777787225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19452732962538271787247320102943055345966881150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9780854012095710861009 : Int) * (4418527764838816708438396 : Int) * (19452732962538271787247320102943055345966881150625 : Int) = (4801886112920003781425246132746014021888322396 : Int) * 4410525247919829308643025 * 39694727231278463777787225 := rfl
  have hBridge23 : ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH4) = N3.frac (4801886112920003781425246132746014021888322396) (19452732962538271787247320102943055345966881150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19452732962538271787247320102943055345966881150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136169130737767902510731240720601387421768168054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19452732962538271787247320102943055345966881150625 + (4801886112920003781425246132746014021888322396 : Int) * 7) * (136169130737767902510731240720601387421768168054375 : Int) = (19486346165328711813717296825872277444120099407397 : Int) * 7 * 19452732962538271787247320102943055345966881150625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH4)) = N3.frac (19486346165328711813717296825872277444120099407397) (136169130737767902510731240720601387421768168054375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136169130737767902510731240720601387421768168054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136169130737767902510731240720601387421768168054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19486346165328711813717296825872277444120099407397 : Int) * 136169130737767902510731240720601387421768168054375 = (19486346165328711813717296825872277444120099407397 : Int) * 136169130737767902510731240720601387421768168054375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH4)) = q11EdgeS004G008082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 3 2 q11EdgeS004G008082P06LogH4 q11EdgeS004G008082P06LogH3 q11EdgeS004G008082P06LogH4_exact hBridge32
theorem q11EdgeS004G008082P06LogH2_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 2 4 = q11EdgeS004G008082P06LogH2 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH2 = N3.frac (17186581561188075252597557669496546134245342610792314936657662344952340064) (85796769872317346833551080021936782497844556312161347372912991269380640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P06LogH3 = N3.frac (19486346165328711813717296825872277444120099407397) (136169130737767902510731240720601387421768168054375) := rfl
  have hInt19 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136169130737767902510731240720601387421768168054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9780854012095710861009 : Int) * (19486346165328711813717296825872277444120099407397 : Int) * (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) = (27227586724605885887341665109189634676431348360045462075064091076211939 : Int) * 4410525247919829308643025 * 136169130737767902510731240720601387421768168054375 := rfl
  have hBridge23 : ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH3) = N3.frac (27227586724605885887341665109189634676431348360045462075064091076211939) (85796769872317346833551080021936782497844556312161347372912991269380640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85796769872317346833551080021936782497844556312161347372912991269380640625 + (27227586724605885887341665109189634676431348360045462075064091076211939 : Int) * 5) * (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) = (17186581561188075252597557669496546134245342610792314936657662344952340064 : Int) * 5 * 85796769872317346833551080021936782497844556312161347372912991269380640625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH3)) = N3.frac (17186581561188075252597557669496546134245342610792314936657662344952340064) (85796769872317346833551080021936782497844556312161347372912991269380640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17186581561188075252597557669496546134245342610792314936657662344952340064 : Int) * 85796769872317346833551080021936782497844556312161347372912991269380640625 = (17186581561188075252597557669496546134245342610792314936657662344952340064 : Int) * 85796769872317346833551080021936782497844556312161347372912991269380640625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH3)) = q11EdgeS004G008082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 2 3 q11EdgeS004G008082P06LogH3 q11EdgeS004G008082P06LogH2 q11EdgeS004G008082P06LogH3_exact hBridge32
theorem q11EdgeS004G008082P06LogH1_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 1 5 = q11EdgeS004G008082P06LogH1 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH1 = N3.frac (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353) (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P06LogH2 = N3.frac (17186581561188075252597557669496546134245342610792314936657662344952340064) (85796769872317346833551080021936782497844556312161347372912991269380640625) := rfl
  have hInt19 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9780854012095710861009 : Int) * (17186581561188075252597557669496546134245342610792314936657662344952340064 : Int) * (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) = (168099445216956551839949449452506260685594695753142880288702751055436219423475323200594806164576 : Int) * 4410525247919829308643025 * 85796769872317346833551080021936782497844556312161347372912991269380640625 := rfl
  have hBridge23 : ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH2) = N3.frac (168099445216956551839949449452506260685594695753142880288702751055436219423475323200594806164576) (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 + (168099445216956551839949449452506260685594695753142880288702751055436219423475323200594806164576 : Int) * 3) * (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 : Int) = (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353 : Int) * 3 * 378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH2)) = N3.frac (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353) (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353 : Int) * 1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 = (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353 : Int) * 1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH2)) = q11EdgeS004G008082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 1 4 q11EdgeS004G008082P06LogH2 q11EdgeS004G008082P06LogH1 q11EdgeS004G008082P06LogH2_exact hBridge32
theorem q11EdgeS004G008082P06LogH0_exact : hsum (q11EdgeS004G008082P06LogY ^ 2) 0 6 = q11EdgeS004G008082P06LogH0 := by
  have hBridge1 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt2 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge6 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge8 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P06LogH0 = N3.frac (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P06LogH1 = N3.frac (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353) (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875) := rfl
  have hInt19 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9780854012095710861009 : Int) * (378913118047473877776410774890675154893622841479405033656494880142061927285858597810285708356384353 : Int) * (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) = (1235364630296776861563511182776301751928154599739623940257808651135752426656579780184851620770017237345717082882588464059 : Int) * 4410525247919829308643025 * 1135226459135469024362672779626952908334698172176436815046886315666686855882764515522051771813671875 := rfl
  have hBridge23 : ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH1) = N3.frac (1235364630296776861563511182776301751928154599739623940257808651135752426656579780184851620770017237345717082882588464059) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 + (1235364630296776861563511182776301751928154599739623940257808651135752426656579780184851620770017237345717082882588464059 : Int) * 1) * (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) = (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684 : Int) * 1 * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH1)) = N3.frac (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684 : Int) * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 = (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684 : Int) * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P06LogY ^ 2) * q11EdgeS004G008082P06LogH1)) = q11EdgeS004G008082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 0 5 q11EdgeS004G008082P06LogH1 q11EdgeS004G008082P06LogH0 q11EdgeS004G008082P06LogH1_exact hBridge32
theorem q11EdgeS004G008082P06LogP0_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P06LogP0 := by
  have hBridge1 : q11EdgeS004G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P06LogP1_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P06LogP1 := by
  have hBridge1 : q11EdgeS004G008082P06LogP1 = N3.frac (9780854012095710861009) (4410525247919829308643025) := rfl
  have hBridge2 : q11EdgeS004G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt4 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge8 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge10 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9780854012095710861009 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 1 * 4410525247919829308643025 := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogP0 * (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9780854012095710861009 : Int) * 4410525247919829308643025 = (9780854012095710861009 : Int) * 4410525247919829308643025 := rfl
  have hBridge19 : (q11EdgeS004G008082P06LogP0 * (q11EdgeS004G008082P06LogY ^ 2)) = q11EdgeS004G008082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 0 q11EdgeS004G008082P06LogP0 q11EdgeS004G008082P06LogP1 q11EdgeS004G008082P06LogP0_exact hBridge19
theorem q11EdgeS004G008082P06LogP2_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P06LogP2 := by
  have hBridge1 : q11EdgeS004G008082P06LogP2 = N3.frac (95665105205928764061792864605131084116498081) (19452732962538271787247320102943055345966881150625) := rfl
  have hBridge2 : q11EdgeS004G008082P06LogP1 = N3.frac (9780854012095710861009) (4410525247919829308643025) := rfl
  have hBridge3 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt4 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge8 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge10 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge9.trans hBridge8
  have hInt11 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19452732962538271787247320102943055345966881150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9780854012095710861009 : Int) * (9780854012095710861009 : Int) * (19452732962538271787247320102943055345966881150625 : Int) = (95665105205928764061792864605131084116498081 : Int) * 4410525247919829308643025 * 4410525247919829308643025 := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogP1 * (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (95665105205928764061792864605131084116498081) (19452732962538271787247320102943055345966881150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19452732962538271787247320102943055345966881150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19452732962538271787247320102943055345966881150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95665105205928764061792864605131084116498081 : Int) * 19452732962538271787247320102943055345966881150625 = (95665105205928764061792864605131084116498081 : Int) * 19452732962538271787247320102943055345966881150625 := rfl
  have hBridge19 : (q11EdgeS004G008082P06LogP1 * (q11EdgeS004G008082P06LogY ^ 2)) = q11EdgeS004G008082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 1 q11EdgeS004G008082P06LogP1 q11EdgeS004G008082P06LogP2 q11EdgeS004G008082P06LogP1_exact hBridge19
theorem q11EdgeS004G008082P06LogP3_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P06LogP3 := by
  have hBridge1 : q11EdgeS004G008082P06LogP3 = N3.frac (935686428070966627747764165945942571018329387799250607394406223729) (85796769872317346833551080021936782497844556312161347372912991269380640625) := rfl
  have hBridge2 : q11EdgeS004G008082P06LogP2 = N3.frac (95665105205928764061792864605131084116498081) (19452732962538271787247320102943055345966881150625) := rfl
  have hBridge3 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt4 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge8 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge10 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge9.trans hBridge8
  have hInt11 : (19452732962538271787247320102943055345966881150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95665105205928764061792864605131084116498081 : Int) * (9780854012095710861009 : Int) * (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) = (935686428070966627747764165945942571018329387799250607394406223729 : Int) * 19452732962538271787247320102943055345966881150625 * 4410525247919829308643025 := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogP2 * (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (935686428070966627747764165945942571018329387799250607394406223729) (85796769872317346833551080021936782497844556312161347372912991269380640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (935686428070966627747764165945942571018329387799250607394406223729 : Int) * 85796769872317346833551080021936782497844556312161347372912991269380640625 = (935686428070966627747764165945942571018329387799250607394406223729 : Int) * 85796769872317346833551080021936782497844556312161347372912991269380640625 := rfl
  have hBridge19 : (q11EdgeS004G008082P06LogP2 * (q11EdgeS004G008082P06LogY ^ 2)) = q11EdgeS004G008082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 2 q11EdgeS004G008082P06LogP2 q11EdgeS004G008082P06LogP3 q11EdgeS004G008082P06LogP2_exact hBridge19
theorem q11EdgeS004G008082P06LogP4_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P06LogP4 := by
  have hBridge1 : q11EdgeS004G008082P06LogP4 = N3.frac (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561) (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625) := rfl
  have hBridge2 : q11EdgeS004G008082P06LogP3 = N3.frac (935686428070966627747764165945942571018329387799250607394406223729) (85796769872317346833551080021936782497844556312161347372912991269380640625) := rfl
  have hBridge3 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt4 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge8 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge10 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge9.trans hBridge8
  have hInt11 : (85796769872317346833551080021936782497844556312161347372912991269380640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (935686428070966627747764165945942571018329387799250607394406223729 : Int) * (9780854012095710861009 : Int) * (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) = (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561 : Int) * 85796769872317346833551080021936782497844556312161347372912991269380640625 * 4410525247919829308643025 := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogP3 * (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561) (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561 : Int) * 378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 = (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561 : Int) * 378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 := rfl
  have hBridge19 : (q11EdgeS004G008082P06LogP3 * (q11EdgeS004G008082P06LogY ^ 2)) = q11EdgeS004G008082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 3 q11EdgeS004G008082P06LogP3 q11EdgeS004G008082P06LogP4 q11EdgeS004G008082P06LogP3_exact hBridge19
theorem q11EdgeS004G008082P06LogP5_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P06LogP5 := by
  have hBridge1 : q11EdgeS004G008082P06LogP5 = N3.frac (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := rfl
  have hBridge2 : q11EdgeS004G008082P06LogP4 = N3.frac (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561) (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625) := rfl
  have hBridge3 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt4 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge8 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge10 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge9.trans hBridge8
  have hInt11 : (378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9151812354061418715389937629418849869663584838616035589554049114996244092471410876682561 : Int) * (9780854012095710861009 : Int) * (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) = (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049 : Int) * 378408819711823008120890926542317636111566057392145605015628771888895618627588171840683923937890625 * 4410525247919829308643025 := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogP4 * (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049 : Int) * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 = (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049 : Int) * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 := rfl
  have hBridge19 : (q11EdgeS004G008082P06LogP4 * (q11EdgeS004G008082P06LogY ^ 2)) = q11EdgeS004G008082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 4 q11EdgeS004G008082P06LogP4 q11EdgeS004G008082P06LogP5 q11EdgeS004G008082P06LogP4_exact hBridge19
theorem q11EdgeS004G008082P06LogP6_exact : (q11EdgeS004G008082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P06LogP6 := by
  have hBridge1 : q11EdgeS004G008082P06LogP6 = N3.frac (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441) (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625) := rfl
  have hBridge2 : q11EdgeS004G008082P06LogP5 = N3.frac (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := rfl
  have hBridge3 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hInt4 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge8 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge10 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge9.trans hBridge8
  have hInt11 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89512540581168719577033579150449164625811237348400033357701965655486468363918863044392632557009027434885164049 : Int) * (9780854012095710861009 : Int) * (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 : Int) = (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441 : Int) * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 * 4410525247919829308643025 := rfl
  have hBridge15 : (q11EdgeS004G008082P06LogP5 * (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441) (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441 : Int) * 7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 = (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441 : Int) * 7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 := rfl
  have hBridge19 : (q11EdgeS004G008082P06LogP5 * (q11EdgeS004G008082P06LogY ^ 2)) = q11EdgeS004G008082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06LogY ^ 2) 5 q11EdgeS004G008082P06LogP5 q11EdgeS004G008082P06LogP6 q11EdgeS004G008082P06LogP5_exact hBridge19
def q11EdgeS004G008082P06LogPositive : QI := ⟨((658491261557 : Rat) / 1099511627776), ((658491261559 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082P06LogPositive_exact : logPos q11EdgeS004G008082P06LogArgument q11EdgeS004G008082P06LogK = q11EdgeS004G008082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P06LogArgument q11EdgeS004G008082P06LogK q11EdgeS004G008082P06LogDown q11EdgeS004G008082P06LogUp q11EdgeS004G008082P06LogY q11EdgeS004G008082P06LogH0 q11EdgeS004G008082P06LogP6 q11EdgeS004G008082P06LogPositive
    q11EdgeS004G008082P06LogDown_exact q11EdgeS004G008082P06LogUp_exact q11EdgeS004G008082P06LogY_exact q11EdgeS004G008082P06LogH0_exact q11EdgeS004G008082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P06LogDown = N3.frac (1000613427529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P06LogUp = N3.frac (500306713765) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P06LogY = N3.frac (-98898200247) (2100125055305) := rfl
  have hBridge7 : q11EdgeS004G008082P06LogH0 = N3.frac (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684) (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625) := rfl
  have hBridge8 : q11EdgeS004G008082P06LogP6 = N3.frac (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441) (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1000613427529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000613427528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2100125055305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100125055304 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98898200247 : Int) * 1 < (0 : Int) * 2100125055305 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98898200246 rfl
  have hBridge16 : q11EdgeS004G008082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082P06LogY) = N3.frac (98898200247) (2100125055305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98898200247) (2100125055305))
  have hInt18 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98898200247 : Int) * (1670217018004834941594188219104403120817183911416620209689723677198065327427945103212399202877070542924825440846482207604684 : Int) * (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) = (-165181457102589370467964575904395570841989588749907614941841421965631452632956536281222939339439701078924395516355450553210664447156948 : Int) * 2100125055305 * 1668981653374538164732624707921626819065255756816880585749465868546929575001288523432214351256300525687479723763599619140625 := rfl
  have hBridge22 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0) = N3.frac (-165181457102589370467964575904395570841989588749907614941841421965631452632956536281222939339439701078924395516355450553210664447156948) (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-165181457102589370467964575904395570841989588749907614941841421965631452632956536281222939339439701078924395516355450553210664447156948 : Int) * (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) = (-330362914205178740935929151808791141683979177499815229883682843931262905265913072562445878678879402157848791032710901106421328894313896 : Int) * 1 * 3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) = N3.frac (-330362914205178740935929151808791141683979177499815229883682843931262905265913072562445878678879402157848791032710901106421328894313896) (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15459200555919012478288306369087964081117767874414377865198289944246559079345162638195507600460847367989726257769620895043146027108750762512861619336646728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98898200247 : Int) * (875509091676204204854058537094606221595008759869203886879336127182981010323445244602085528179858734558202124841518376322170002665441 : Int) * (15459200555919012478288306369087964081117767874414377865198289944246559079345162638195507600460847367989726257769620895043146027108750762512861619336646728515625 : Int) = (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * 2100125055305 * 7361085720523381562879680511411098576288059573979283674197491264926756584760854576749691200913838700767752829859675323923005648495648293535400390625 := rfl
  have hBridge32 : ((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) = N3.frac (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927) (15459200555919012478288306369087964081117767874414377865198289944246559079345162638195507600460847367989726257769620895043146027108750762512861619336646728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2100125055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98898200247 : Int) * (-98898200247 : Int) * (4410525247919829308643025 : Int) = (9780854012095710861009 : Int) * 2100125055305 * 2100125055305 := rfl
  have hBridge37 : (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) = N3.frac (9780854012095710861009) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082P06LogY ^ 2) = (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogY) := pow_two q11EdgeS004G008082P06LogY
  have hBridge39 : (q11EdgeS004G008082P06LogY ^ 2) = N3.frac (9780854012095710861009) (4410525247919829308643025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4410525247919829308643025 - (9780854012095710861009 : Int) * 1) * (4410525247919829308643025 : Int) = (4400744393907733597782016 : Int) * 1 * 4410525247919829308643025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2)) = N3.frac (4400744393907733597782016) (4410525247919829308643025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15459200555919012478288306369087964081117767874414377865198289944246559079345162638195507600460847367989726257769620895043146027108750762512861619336646728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4410525247919829308643025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15424917976116875230651060766651468699730443081071054160213979690269104535100817206609256350223602835321703831366025445214754220703474728001193849651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4400744393907733597782016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * 4410525247919829308643025 * (15424917976116875230651060766651468699730443081071054160213979690269104535100817206609256350223602835321703831366025445214754220703474728001193849651200000000000 : Int) = (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * 15459200555919012478288306369087964081117767874414377865198289944246559079345162638195507600460847367989726257769620895043146027108750762512861619336646728515625 * (4400744393907733597782016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))) = N3.frac (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927) (15424917976116875230651060766651468699730443081071054160213979690269104535100817206609256350223602835321703831366025445214754220703474728001193849651200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15424917976116875230651060766651468699730443081071054160213979690269104535100817206609256350223602835321703831366025445214754220703474728001193849651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) = (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * 1 * 15424917976116875230651060766651468699730443081071054160213979690269104535100817206609256350223602835321703831366025445214754220703474728001193849651200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2)))) = N3.frac (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927) (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G008082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G008082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((500306713765 : Int) * 1099511627776 - (1000613427529 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082P06LogUp - q11EdgeS004G008082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1000613427529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1000613427529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1000613427529 : Int) = (1 : Int) * 1099511627776 * (1000613427529 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082P06LogUp - q11EdgeS004G008082P06LogDown) / q11EdgeS004G008082P06LogDown) = N3.frac (1) (1000613427529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1542491797611687523065106076665146869973044308107105416021397969026910453510081720660925635022360283532170383136602544521475422070347472800119384965120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-330362914205178740935929151808791141683979177499815229883682843931262905265913072562445878678879402157848791032710901106421328894313896 : Int) * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 - (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * 3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625) * (1542491797611687523065106076665146869973044308107105416021397969026910453510081720660925635022360283532170383136602544521475422070347472800119384965120000000000 : Int) = (-145384274264346208559435509964521127169432577863898967479723486207751920022613061386186578866582013768724445149478850207634308827269537019892451396639521682219 : Int) * 3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) = N3.frac (-145384274264346208559435509964521127169432577863898967479723486207751920022613061386186578866582013768724445149478850207634308827269537019892451396639521682219) (1542491797611687523065106076665146869973044308107105416021397969026910453510081720660925635022360283532170383136602544521475422070347472800119384965120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1542491797611687523065106076665146869973044308107105416021397969026910453510081720660925635022360283532170383136602544521475422070347472800119384965120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-145384274264346208559435509964521127169432577863898967479723486207751920022613061386186578866582013768724445149478850207634308827269537019892451396639521682219 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1542491797611687523065106076665146869973044308107105416021397969026910453510081720660925635022360283532170383136602544521475422070347472800119384965120000000000) * (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 : Int) = (45106912416359217772518976327880780096308708394648322810093708956607255849613766657701966017739942390128058392443835603869100595230891053914960466456769779697991023073 : Int) * 1542491797611687523065106076665146869973044308107105416021397969026910453510081720660925635022360283532170383136602544521475422070347472800119384965120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogK : Rat) * L2.lo)) = N3.frac (45106912416359217772518976327880780096308708394648322810093708956607255849613766657701966017739942390128058392443835603869100595230891053914960466456769779697991023073) (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-330362914205178740935929151808791141683979177499815229883682843931262905265913072562445878678879402157848791032710901106421328894313896 : Int) * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 + (86586273466662324336520090612242243686915232069263663533063320232563915969366462039596950399752430562509092818877377521040272309183307764563927 : Int) * 3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625) * (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) = (-726921371321730869624630616497956962806981664835007463568153292511432533986424841803100955599985989649721426242533126019985906381592643018917638616582079283241 : Int) * 3505070187096232303087936665261715994994991474689020970904677802056330333687521205719340952850752837739118928015095772893582014697265625 * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) = N3.frac (-726921371321730869624630616497956962806981664835007463568153292511432533986424841803100955599985989649721426242533126019985906381592643018917638616582079283241) (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1000613427529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-726921371321730869624630616497956962806981664835007463568153292511432533986424841803100955599985989649721426242533126019985906381592643018917638616582079283241 : Int) * 1000613427529 + (1 : Int) * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000) * (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) = (-726921371314023138770864001997307261538799459661583546477548156209202129535481302432625092221108008185571686002113946307638046137683124661711342450182079283241 : Int) * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 * 1000613427529 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogUp - q11EdgeS004G008082P06LogDown) / q11EdgeS004G008082P06LogDown)) = N3.frac (-726921371314023138770864001997307261538799459661583546477548156209202129535481302432625092221108008185571686002113946307638046137683124661711342450182079283241) (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-726921371314023138770864001997307261538799459661583546477548156209202129535481302432625092221108008185571686002113946307638046137683124661711342450182079283241 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000) * (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 : Int) = (45106912416434490272851261550667467712750983395051028135005178647721445279864655274337145259725806347758479954166414765472561043613191573059084408286528241532508571167 : Int) * 7712458988058437615325530383325734349865221540535527080106989845134552267550408603304628175111801417660851915683012722607377110351737364000596924825600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogUp - q11EdgeS004G008082P06LogDown) / q11EdgeS004G008082P06LogDown)) + ((q11EdgeS004G008082P06LogK : Rat) * L2.hi)) = N3.frac (45106912416434490272851261550667467712750983395051028135005178647721445279864655274337145259725806347758479954166414765472561043613191573059084408286528241532508571167) (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (658491261557 : Int) * 75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 ≤ (45106912416359217772518976327880780096308708394648322810093708956607255849613766657701966017739942390128058392443835603869100595230891053914960466456769779697991023073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884069037111868813729790901240942307308841502370808987768598783287906668572821783484993046038192636345977839978174263665915605528720016398959002623027456029803675648 rfl
  have hInt115 : (45106912416359217772518976327880780096308708394648322810093708956607255849613766657701966017739942390128058392443835603869100595230891053914960466456769779697991023073 : Int) * 1099511627776 < ((658491261557 : Int)+1) * 75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70432913268146311023433591748424432203093712604421447653901223923104205319224137233161766476537993082998279149113746855546751487749965178919370341376972543970196324351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogK : Rat) * L2.lo))) = N3.frac (658491261557) 1099511627776 := root129_rdn_cert (658491261557 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((658491261559 : Int)-1) * 75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 < (45106912416434490272851261550667467712750983395051028135005178647721445279864655274337145259725806347758479954166414765472561043613191573059084408286528241532508571167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12330076098974115168668116229242895430315874703051555515549119622864353627790623068241316359376314063682789358524408979711318264015600447811891907203387904500109934591 rfl
  have hInt119 : (45106912416434490272851261550667467712750983395051028135005178647721445279864655274337145259725806347758479954166414765472561043613191573059084408286528241532508571167 : Int) * 1099511627776 ≤ (658491261559 : Int) * 75316982305258179837163382649665374510402554106792256641669822706392111987796959016646759522576185719344256989091921119212667093278685195318329344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62986906206284064668495266420422479080086679403740701126120703083527758360006335948405443163199871655661467630567512139501348829263084747506437436796612095499890065408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogUp - q11EdgeS004G008082P06LogDown) / q11EdgeS004G008082P06LogDown)) + ((q11EdgeS004G008082P06LogK : Rat) * L2.hi))) = N3.frac (658491261559) 1099511627776 := root129_rup_cert (658491261559 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082P06LogPositive.lo = N3.frac (658491261557) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G008082P06LogPositive.hi = N3.frac (658491261559) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (658491261557 : Int) * 1099511627776 = (658491261557 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogK : Rat) * L2.lo))) = q11EdgeS004G008082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (658491261559 : Int) * 1099511627776 = (658491261559 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082P06LogY * q11EdgeS004G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P06LogY) * q11EdgeS004G008082P06LogP6) / ((1 : Rat) - (q11EdgeS004G008082P06LogY ^ 2))))) + ((q11EdgeS004G008082P06LogUp - q11EdgeS004G008082P06LogDown) / q11EdgeS004G008082P06LogDown)) + ((q11EdgeS004G008082P06LogK : Rat) * L2.hi))) = q11EdgeS004G008082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082P06LogValue : QI := ⟨((658491261557 : Rat) / 1099511627776), ((658491261559 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082P06LogValue_exact : logI q11EdgeS004G008082P06LogArgument = q11EdgeS004G008082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P06LogArgument q11EdgeS004G008082P06LogK q11EdgeS004G008082P06LogPositive q11EdgeS004G008082P06LogValue q11EdgeS004G008082P06LogK_exact q11EdgeS004G008082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P06LogArgument = N3.frac (13297278400206086617255240079139182798641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (13297278400206086617255240079139182798641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13297278400206086617255240079139182798640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P06LogPositive.lo = N3.frac (658491261557) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G008082P06LogPositive.hi = N3.frac (658491261559) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G008082P06LogValue.lo = N3.frac (658491261557) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G008082P06LogValue.hi = N3.frac (658491261559) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (658491261557 : Int) * 1099511627776 = (658491261557 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G008082P06LogPositive.lo = q11EdgeS004G008082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (658491261559 : Int) * 1099511627776 = (658491261559 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G008082P06LogPositive.hi = q11EdgeS004G008082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P06AtanMagnitude : Rat := ((101422382924618379129 : Rat) / 54870562618750000000)
def q11EdgeS004G008082P06AtanReduced : Rat := ((54870562618750000000 : Rat) / 101422382924618379129)
def q11EdgeS004G008082P06AtanRatio : Rat := ((8318742312881620871 : Rat) / 257715328467986758258)
def q11EdgeS004G008082P06AtanDown : Rat := ((4436364901 : Rat) / 137438953472)
def q11EdgeS004G008082P06AtanUp : Rat := ((35490919209 : Rat) / 1099511627776)
def q11EdgeS004G008082P06AtanIndex : Nat := 2
theorem q11EdgeS004G008082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P06AtanArgument = q11EdgeS004G008082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P06AtanArgument = N3.frac (101422382924618379129) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (101422382924618379129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101422382924618379129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P06AtanMagnitude = N3.frac (101422382924618379129) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101422382924618379129 : Int) * 54870562618750000000 = (101422382924618379129 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082P06AtanArgument = q11EdgeS004G008082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P06AtanMagnitude = q11EdgeS004G008082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P06AtanMagnitude = N3.frac (101422382924618379129) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (101422382924618379129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46551820305868379128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (101422382924618379129 : Int) = (54870562618750000000 : Int) * 1 * (101422382924618379129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P06AtanMagnitude) = N3.frac (54870562618750000000) (101422382924618379129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P06AtanReduced = N3.frac (54870562618750000000) (101422382924618379129) := rfl
  have hInt14 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 101422382924618379129 = (54870562618750000000 : Int) * 101422382924618379129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P06AtanMagnitude) = q11EdgeS004G008082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P06AtanIndex_exact : atIdx q11EdgeS004G008082P06AtanReduced = q11EdgeS004G008082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P06AtanReduced = N3.frac (54870562618750000000) (101422382924618379129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (101422382924618379129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101422382924618379128 rfl
  have hInt12 : (1 : Int) * 101422382924618379129 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337542118025381620871 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (101422382924618379129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101422382924618379128 rfl
  have hInt24 : (3 : Int) * 101422382924618379129 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134697352176144862613 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (101422382924618379129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101422382924618379128 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (54870562618750000000 : Int) * 8 < (5 : Int) * 101422382924618379129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68147413673091895644 rfl
  have hBridge37 : q11EdgeS004G008082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G008082P06AtanIndex]
theorem q11EdgeS004G008082P06AtanRatio_exact : (q11EdgeS004G008082P06AtanReduced - (q11EdgeS004G008082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P06AtanReduced * ((q11EdgeS004G008082P06AtanIndex : Rat) / 4)) = q11EdgeS004G008082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P06AtanReduced = N3.frac (54870562618750000000) (101422382924618379129) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G008082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202844765849236758258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 2 - (1 : Int) * 101422382924618379129) * (202844765849236758258 : Int) = (8318742312881620871 : Int) * 101422382924618379129 * 2 := rfl
  have hBridge16 : (q11EdgeS004G008082P06AtanReduced - ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8318742312881620871) (202844765849236758258) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (101422382924618379129 : Int) = (27435281309375000000 : Int) * 101422382924618379129 * 2 := rfl
  have hBridge22 : (q11EdgeS004G008082P06AtanReduced * ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (27435281309375000000) (101422382924618379129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 101422382924618379129 + (27435281309375000000 : Int) * 1) * (101422382924618379129 : Int) = (128857664233993379129 : Int) * 1 * 101422382924618379129 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P06AtanReduced * ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (128857664233993379129) (101422382924618379129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202844765849236758258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (101422382924618379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257715328467986758258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128857664233993379129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8318742312881620871 : Int) * 101422382924618379129 * (257715328467986758258 : Int) = (8318742312881620871 : Int) * 202844765849236758258 * (128857664233993379129 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P06AtanReduced - ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P06AtanReduced * ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8318742312881620871) (257715328467986758258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P06AtanRatio = N3.frac (8318742312881620871) (257715328467986758258) := rfl
  have hInt35 : (257715328467986758258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (257715328467986758258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8318742312881620871 : Int) * 257715328467986758258 = (8318742312881620871 : Int) * 257715328467986758258 := rfl
  have hBridge38 : ((q11EdgeS004G008082P06AtanReduced - ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P06AtanReduced * ((q11EdgeS004G008082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P06AtanDown_exact : rdn q11EdgeS004G008082P06AtanRatio = q11EdgeS004G008082P06AtanDown := by
  have hBridge1 : q11EdgeS004G008082P06AtanRatio = N3.frac (8318742312881620871) (257715328467986758258) := rfl
  have hInt2 : 0 < (257715328467986758258 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35490919208 : Int) * 257715328467986758258 ≤ (8318742312881620871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165057605318000093232 rfl
  have hInt4 : (8318742312881620871 : Int) * 1099511627776 < ((35490919208 : Int)+1) * 257715328467986758258 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92657723149986665025 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P06AtanRatio) = N3.frac (35490919208) 1099511627776 := root129_rdn_cert (35490919208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35490919208 : Int) * 137438953472 = (4436364901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P06AtanRatio) = q11EdgeS004G008082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P06AtanUp_exact : rup q11EdgeS004G008082P06AtanRatio = q11EdgeS004G008082P06AtanUp := by
  have hBridge1 : q11EdgeS004G008082P06AtanRatio = N3.frac (8318742312881620871) (257715328467986758258) := rfl
  have hInt2 : 0 < (257715328467986758258 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35490919209 : Int)-1) * 257715328467986758258 < (8318742312881620871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165057605318000093231 rfl
  have hInt4 : (8318742312881620871 : Int) * 1099511627776 ≤ (35490919209 : Int) * 257715328467986758258 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92657723149986665026 rfl
  have hBridge5 : (rup q11EdgeS004G008082P06AtanRatio) = N3.frac (35490919209) 1099511627776 := root129_rup_cert (35490919209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P06AtanUp = N3.frac (35490919209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35490919209 : Int) * 1099511627776 = (35490919209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P06AtanRatio) = q11EdgeS004G008082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P06AtanH0 : Rat := ((8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G008082P06AtanH1 : Rat := ((146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G008082P06AtanH2 : Rat := ((4667337420137014143679083146657853745570787855169837444465714809170477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G008082P06AtanH3 : Rat := ((35295778517125064034042076269805347030358249039 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G008082P06AtanH4 : Rat := ((207606993244450966744415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G008082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P06AtanP1 : Rat := ((19681333534824739801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G008082P06AtanP2 : Rat := ((387354889709016887361171769207353519601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G008082P06AtanP3 : Rat := ((7623660780708412562048722246422687644778978269426378339401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G008082P06AtanP4 : Rat := ((150043810581484636908529333705820617219414905402358840182334170428922291199201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G008082P06AtanP5 : Rat := ((2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G008082P06AtanP6 : Rat := ((58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G008082P06AtanH6_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 6 0 = q11EdgeS004G008082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P06AtanH5_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 5 1 = q11EdgeS004G008082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19681333534824739801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH6)) = q11EdgeS004G008082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P06AtanDown ^ 2) 5 0 q11EdgeS004G008082P06AtanH6 q11EdgeS004G008082P06AtanH5 q11EdgeS004G008082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7237e7063ceab71a : q11EdgeS004G008082P06AtanH4 = N3.frac (207606993244450966744415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanH4_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 4 2 = q11EdgeS004G008082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH4 = N3.frac (207606993244450966744415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7237e7063ceab71a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19681333534824739801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-19681333534824739801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH5) = N3.frac (-19681333534824739801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-19681333534824739801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207606993244450966744415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH5)) = N3.frac (207606993244450966744415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207606993244450966744415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207606993244450966744415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH5)) = q11EdgeS004G008082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P06AtanDown ^ 2) 4 1 q11EdgeS004G008082P06AtanH5 q11EdgeS004G008082P06AtanH4 q11EdgeS004G008082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_54a7595014ce10e9 : q11EdgeS004G008082P06AtanH3 = N3.frac (35295778517125064034042076269805347030358249039) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanH3_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 3 3 = q11EdgeS004G008082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH3 = N3.frac (35295778517125064034042076269805347030358249039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_54a7595014ce10e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P06AtanH4 = N3.frac (207606993244450966744415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7237e7063ceab71a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19681333534824739801 : Int) * (207606993244450966744415 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4085982478206146021500210581379656444961415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH4) = N3.frac (-4085982478206146021500210581379656444961415) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4085982478206146021500210581379656444961415 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35295778517125064034042076269805347030358249039 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH4)) = N3.frac (35295778517125064034042076269805347030358249039) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35295778517125064034042076269805347030358249039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35295778517125064034042076269805347030358249039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH4)) = q11EdgeS004G008082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P06AtanDown ^ 2) 3 2 q11EdgeS004G008082P06AtanH4 q11EdgeS004G008082P06AtanH3 q11EdgeS004G008082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_658e83ca1a1606f6 : q11EdgeS004G008082P06AtanH2 = N3.frac (4667337420137014143679083146657853745570787855169837444465714809170477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanH2_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 2 4 = q11EdgeS004G008082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH2 = N3.frac (4667337420137014143679083146657853745570787855169837444465714809170477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_658e83ca1a1606f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P06AtanH3 = N3.frac (35295778517125064034042076269805347030358249039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_54a7595014ce10e9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19681333534824739801 : Int) * (35295778517125064034042076269805347030358249039 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-694667989366840149395443433659453727369483207063347577097133301239 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH3) = N3.frac (-694667989366840149395443433659453727369483207063347577097133301239) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-694667989366840149395443433659453727369483207063347577097133301239 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667337420137014143679083146657853745570787855169837444465714809170477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH3)) = N3.frac (4667337420137014143679083146657853745570787855169837444465714809170477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667337420137014143679083146657853745570787855169837444465714809170477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667337420137014143679083146657853745570787855169837444465714809170477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH3)) = q11EdgeS004G008082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P06AtanDown ^ 2) 2 3 q11EdgeS004G008082P06AtanH3 q11EdgeS004G008082P06AtanH2 q11EdgeS004G008082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_142beaff3e17ee03 : q11EdgeS004G008082P06AtanH1 = N3.frac (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanH1_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 1 5 = q11EdgeS004G008082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH1 = N3.frac (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_142beaff3e17ee03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P06AtanH2 = N3.frac (4667337420137014143679083146657853745570787855169837444465714809170477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_658e83ca1a1606f6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19681333534824739801 : Int) * (4667337420137014143679083146657853745570787855169837444465714809170477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-91859424485285002275707087706283529389406903097963213168177924142158321885913730176055077 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH2) = N3.frac (-91859424485285002275707087706283529389406903097963213168177924142158321885913730176055077) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-91859424485285002275707087706283529389406903097963213168177924142158321885913730176055077 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH2)) = N3.frac (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH2)) = q11EdgeS004G008082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P06AtanDown ^ 2) 1 4 q11EdgeS004G008082P06AtanH2 q11EdgeS004G008082P06AtanH1 q11EdgeS004G008082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_335ec398ffc3cb5f : q11EdgeS004G008082P06AtanH0 = N3.frac (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanH0_exact : hsum (-q11EdgeS004G008082P06AtanDown ^ 2) 0 6 = q11EdgeS004G008082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge8 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (-19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P06AtanH0 = N3.frac (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_335ec398ffc3cb5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P06AtanH1 = N3.frac (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_142beaff3e17ee03
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19681333534824739801 : Int) * (146956675117160429350227716044345702471513467764661809879628210763627241754779954747437943003 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2892303338149713956020223122507192270976482874680827724526106303867020985123455717564768998886115536974143562403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH1) = N3.frac (-2892303338149713956020223122507192270976482874680827724526106303867020985123455717564768998886115536974143562403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2892303338149713956020223122507192270976482874680827724526106303867020985123455717564768998886115536974143562403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH1)) = N3.frac (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P06AtanDown ^ 2)) * q11EdgeS004G008082P06AtanH1)) = q11EdgeS004G008082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P06AtanDown ^ 2) 0 5 q11EdgeS004G008082P06AtanH1 q11EdgeS004G008082P06AtanH0 q11EdgeS004G008082P06AtanH1_exact hBridge33
theorem q11EdgeS004G008082P06AtanP0_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fcb546bed2548951 : q11EdgeS004G008082P06AtanP1 = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanP1_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP1 = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fcb546bed2548951
  have hBridge2 : q11EdgeS004G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge10 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19681333534824739801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06AtanP0 * (q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19681333534824739801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (19681333534824739801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P06AtanP0 * (q11EdgeS004G008082P06AtanDown ^ 2)) = q11EdgeS004G008082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06AtanDown ^ 2) 0 q11EdgeS004G008082P06AtanP0 q11EdgeS004G008082P06AtanP1 q11EdgeS004G008082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0344a77797090be : q11EdgeS004G008082P06AtanP2 = N3.frac (387354889709016887361171769207353519601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanP2_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP2 = N3.frac (387354889709016887361171769207353519601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e0344a77797090be
  have hBridge2 : q11EdgeS004G008082P06AtanP1 = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fcb546bed2548951
  have hBridge3 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge10 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19681333534824739801 : Int) * (19681333534824739801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (387354889709016887361171769207353519601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06AtanP1 * (q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (387354889709016887361171769207353519601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387354889709016887361171769207353519601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (387354889709016887361171769207353519601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P06AtanP1 * (q11EdgeS004G008082P06AtanDown ^ 2)) = q11EdgeS004G008082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06AtanDown ^ 2) 1 q11EdgeS004G008082P06AtanP1 q11EdgeS004G008082P06AtanP2 q11EdgeS004G008082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87558fcf7430e912 : q11EdgeS004G008082P06AtanP3 = N3.frac (7623660780708412562048722246422687644778978269426378339401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanP3_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP3 = N3.frac (7623660780708412562048722246422687644778978269426378339401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_87558fcf7430e912
  have hBridge2 : q11EdgeS004G008082P06AtanP2 = N3.frac (387354889709016887361171769207353519601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e0344a77797090be
  have hBridge3 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge10 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387354889709016887361171769207353519601 : Int) * (19681333534824739801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (7623660780708412562048722246422687644778978269426378339401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06AtanP2 * (q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (7623660780708412562048722246422687644778978269426378339401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7623660780708412562048722246422687644778978269426378339401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (7623660780708412562048722246422687644778978269426378339401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P06AtanP2 * (q11EdgeS004G008082P06AtanDown ^ 2)) = q11EdgeS004G008082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06AtanDown ^ 2) 2 q11EdgeS004G008082P06AtanP2 q11EdgeS004G008082P06AtanP3 q11EdgeS004G008082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bfe710fd79f72cca : q11EdgeS004G008082P06AtanP4 = N3.frac (150043810581484636908529333705820617219414905402358840182334170428922291199201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanP4_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP4 = N3.frac (150043810581484636908529333705820617219414905402358840182334170428922291199201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bfe710fd79f72cca
  have hBridge2 : q11EdgeS004G008082P06AtanP3 = N3.frac (7623660780708412562048722246422687644778978269426378339401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_87558fcf7430e912
  have hBridge3 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge10 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7623660780708412562048722246422687644778978269426378339401 : Int) * (19681333534824739801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (150043810581484636908529333705820617219414905402358840182334170428922291199201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06AtanP3 * (q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (150043810581484636908529333705820617219414905402358840182334170428922291199201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150043810581484636908529333705820617219414905402358840182334170428922291199201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (150043810581484636908529333705820617219414905402358840182334170428922291199201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P06AtanP3 * (q11EdgeS004G008082P06AtanDown ^ 2)) = q11EdgeS004G008082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06AtanDown ^ 2) 3 q11EdgeS004G008082P06AtanP3 q11EdgeS004G008082P06AtanP4 q11EdgeS004G008082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e097521ae111ba4c : q11EdgeS004G008082P06AtanP5 = N3.frac (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanP5_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP5 = N3.frac (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e097521ae111ba4c
  have hBridge2 : q11EdgeS004G008082P06AtanP4 = N3.frac (150043810581484636908529333705820617219414905402358840182334170428922291199201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bfe710fd79f72cca
  have hBridge3 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge10 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150043810581484636908529333705820617219414905402358840182334170428922291199201 : Int) * (19681333534824739801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06AtanP4 * (q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P06AtanP4 * (q11EdgeS004G008082P06AtanDown ^ 2)) = q11EdgeS004G008082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06AtanDown ^ 2) 4 q11EdgeS004G008082P06AtanP4 q11EdgeS004G008082P06AtanP5 q11EdgeS004G008082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0a341baeb02c123 : q11EdgeS004G008082P06AtanP6 = N3.frac (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanP6_exact : (q11EdgeS004G008082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P06AtanP6 = N3.frac (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f0a341baeb02c123
  have hBridge2 : q11EdgeS004G008082P06AtanP5 = N3.frac (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e097521ae111ba4c
  have hBridge3 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4436364901 : Int) * (4436364901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19681333534824739801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P06AtanDown ^ 2) = (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanDown) := pow_two q11EdgeS004G008082P06AtanDown
  have hBridge10 : (q11EdgeS004G008082P06AtanDown ^ 2) = N3.frac (19681333534824739801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2953062280890264726373907799815541542552249501942120226399895437639388540693997170394427084099001 : Int) * (19681333534824739801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P06AtanP5 * (q11EdgeS004G008082P06AtanDown ^ 2)) = N3.frac (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P06AtanP5 * (q11EdgeS004G008082P06AtanDown ^ 2)) = q11EdgeS004G008082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P06AtanDown ^ 2) 5 q11EdgeS004G008082P06AtanP5 q11EdgeS004G008082P06AtanP6 q11EdgeS004G008082P06AtanP5_exact hBridge19
def q11EdgeS004G008082P06AtanSeries : QI := ⟨((9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979 : Rat) / (45045 * 2 ^ 481)), ((9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G008082P06AtanShifted : QI := ⟨((13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G008082P06AtanPositive : QI := ⟨((5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127 : Rat) / (859165191650390625 * 2 ^ 481)), ((28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G008082P06AtanValue : QI := ⟨((295461072057 : Rat) / 274877906944), ((590922144115 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ceb8ae3b51b6eece : q11EdgeS004G008082P06AtanSeries.lo = N3.frac (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fccc284fbdc8652 : q11EdgeS004G008082P06AtanSeries.hi = N3.frac (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanSeries_exact : atser q11EdgeS004G008082P06AtanRatio = q11EdgeS004G008082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P06AtanRatio q11EdgeS004G008082P06AtanDown q11EdgeS004G008082P06AtanUp q11EdgeS004G008082P06AtanH0 q11EdgeS004G008082P06AtanP6 q11EdgeS004G008082P06AtanSeries
    q11EdgeS004G008082P06AtanDown_exact q11EdgeS004G008082P06AtanUp_exact q11EdgeS004G008082P06AtanH0_exact q11EdgeS004G008082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P06AtanDown = N3.frac (4436364901) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G008082P06AtanUp = N3.frac (35490919209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P06AtanH0 = N3.frac (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_335ec398ffc3cb5f
  have hBridge7 : q11EdgeS004G008082P06AtanP6 = N3.frac (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f0a341baeb02c123
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4436364901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4436364901 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4436364901 : Int) * (8330112547156654391912319251181546874782325309859863404724255427247855753565525639042593469110014805812816260881757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (36955418925585488892867311395448417334170550019826247237373044360801146292629003548664156910371497392098308835737886066011057 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanH0) = N3.frac (36955418925585488892867311395448417334170550019826247237373044360801146292629003548664156910371497392098308835737886066011057) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4436364901 : Int) * (58120203699311602531202168836400712946215893638220024225238027519944828194875607356998597405201169442048354349038801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) = N3.frac (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) / (13 : Rat)) = N3.frac (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((36955418925585488892867311395448417334170550019826247237373044360801146292629003548664156910371497392098308835737886066011057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanH0) - ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) / (13 : Rat))) = N3.frac (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((36955418925585488892867311395448417334170550019826247237373044360801146292629003548664156910371497392098308835737886066011057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (257842431730596351331488059160884134085968491304948507588215703659955313260221332539645954234664142956857072778886439843523701 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9074885648118756345318769547655293361433736829043949014298776066606282432249223485041405637717403184510933617102848879363478320390211456265129130909 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanH0) + ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) / (13 : Rat))) = N3.frac (9074885648118756345318769547655293361433736829043949014298776066606282432249223485041405637717403184510933617102848879363478320390211456265129130909) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35490919209 : Int) * 137438953472 - (4436364901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G008082P06AtanUp - q11EdgeS004G008082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9074885648118756345318769547655293361433736829043949014298776066606282432249223485041405637717403184510933617102848879363478320390211456265129130909 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanH0) + ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P06AtanUp - q11EdgeS004G008082P06AtanDown)) = N3.frac (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082P06AtanSeries.lo = N3.frac (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ceb8ae3b51b6eece
  have hBridge52 : q11EdgeS004G008082P06AtanSeries.hi = N3.frac (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fccc284fbdc8652
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanH0) - ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) / (13 : Rat))) = q11EdgeS004G008082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanH0) + ((q11EdgeS004G008082P06AtanDown * q11EdgeS004G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P06AtanUp - q11EdgeS004G008082P06AtanDown)) = q11EdgeS004G008082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5823416cbfc2860b : q11EdgeS004G008082P06AtanShifted.lo = N3.frac (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dafbb8212ec74744 : q11EdgeS004G008082P06AtanShifted.hi = N3.frac (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanShifted_exact : atanS q11EdgeS004G008082P06AtanReduced = q11EdgeS004G008082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P06AtanReduced q11EdgeS004G008082P06AtanRatio q11EdgeS004G008082P06AtanIndex q11EdgeS004G008082P06AtanSeries q11EdgeS004G008082P06AtanShifted
    q11EdgeS004G008082P06AtanIndex_exact q11EdgeS004G008082P06AtanRatio_exact q11EdgeS004G008082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P06AtanSeries.lo = N3.frac (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ceb8ae3b51b6eece
  have hBridge9 : q11EdgeS004G008082P06AtanSeries.hi = N3.frac (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fccc284fbdc8652
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9074885648118756343531921495762260646706524579059021965083014421862989274662888658677915316824069350011187154256626368672458806032528428149509882979 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G008082P06AtanSeries.lo) = N3.frac (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9074885648374541113567954019411498759295574049746759757206277957429561541796816428268499461594186589818757678123821908939683476523149472908574030749 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G008082P06AtanSeries.hi) = N3.frac (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P06AtanShifted.lo = N3.frac (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5823416cbfc2860b
  have hBridge21 : q11EdgeS004G008082P06AtanShifted.hi = N3.frac (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dafbb8212ec74744
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G008082P06AtanSeries.lo) = q11EdgeS004G008082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G008082P06AtanSeries.hi) = q11EdgeS004G008082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c243c89b250d548 : q11EdgeS004G008082P06AtanPositive.lo = N3.frac (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf328dc37a9c5a83 : q11EdgeS004G008082P06AtanPositive.hi = N3.frac (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P06AtanPositive_exact : atanP q11EdgeS004G008082P06AtanMagnitude = q11EdgeS004G008082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P06AtanMagnitude q11EdgeS004G008082P06AtanReduced q11EdgeS004G008082P06AtanShifted q11EdgeS004G008082P06AtanPositive
    q11EdgeS004G008082P06AtanReduced_exact q11EdgeS004G008082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P06AtanMagnitude = N3.frac (101422382924618379129) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (101422382924618379129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46551820305868379128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P06AtanShifted.lo = N3.frac (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5823416cbfc2860b
  have hBridge24 : q11EdgeS004G008082P06AtanShifted.hi = N3.frac (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dafbb8212ec74744
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2660186070900046950480030520854703524566439257647648346395376387283667847800668149735225172023076487691115037994111586450666107142609285920916853853303620137804137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P06AtanShifted.hi) = N3.frac (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (13300930354475841215802207309841144017798873232482645175827575186860914739671405894160741769241626990636417694405888749290053340858753696658597039356721664224401651 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P06AtanShifted.lo) = N3.frac (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P06AtanPositive.lo = N3.frac (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c243c89b250d548
  have hBridge46 : q11EdgeS004G008082P06AtanPositive.hi = N3.frac (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf328dc37a9c5a83
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P06AtanShifted.hi) = q11EdgeS004G008082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P06AtanShifted.lo) = q11EdgeS004G008082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P06AtanValue_exact : atanI q11EdgeS004G008082P06AtanArgument = q11EdgeS004G008082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P06AtanArgument q11EdgeS004G008082P06AtanMagnitude q11EdgeS004G008082P06AtanPositive q11EdgeS004G008082P06AtanValue
    q11EdgeS004G008082P06AtanMagnitude_exact q11EdgeS004G008082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P06AtanArgument = N3.frac (101422382924618379129) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (101422382924618379129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101422382924618379129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P06AtanPositive.lo = N3.frac (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c243c89b250d548
  have hBridge10 : q11EdgeS004G008082P06AtanPositive.hi = N3.frac (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf328dc37a9c5a83
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1181844288228 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5124621236390663803184349945244565322089914983363827904368185190273896542996582966147636150445132696511688797487038498520295595112614225786065964523367785721495552 rfl
  have hInt13 : (5765872332978548369348631448318922771877481038915335132652669869463886279189731251015170388912313225389934820743077144873257610379413819857255675383246322202943127 : Int) * 1099511627776 < ((1181844288228 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 239574146642473329940346680122911188623494567735706149070029121185639817749279703160804569636005755670867511730939457424736679685723360106490835476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P06AtanPositive.lo) = N3.frac (1181844288228) 1099511627776 := root129_rdn_cert (1181844288228 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1181844288230 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25623106546257773221318669555695913706788106046584156918487086683024177014943653733701301026326559755686928835103869145144793942831657566006386858721459158923608063 rfl
  have hInt17 : (28829361664917135383475207420602815892748845665966459132180491335654344246616546467377724444453968141501542617282083368634129154481811281130891413695986487126648589 : Int) * 1099511627776 ≤ (1181844288230 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1197870368907912444304813571141468846778941708913513348703984874273504788785659612840902574079132505225852710986020634580367431160030363456397141278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G008082P06AtanPositive.hi) = N3.frac (1181844288230) 1099511627776 := root129_rup_cert (1181844288230 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P06AtanValue.lo = N3.frac (295461072057) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G008082P06AtanValue.hi = N3.frac (590922144115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181844288228 : Int) * 274877906944 = (295461072057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P06AtanPositive.lo) = q11EdgeS004G008082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1181844288230 : Int) * 549755813888 = (590922144115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P06AtanPositive.hi) = q11EdgeS004G008082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P06 : EV := ⟨⟨((-38824026165 : Rat) / 274877906944), ((-9706006541 : Rat) / 68719476736)⟩, ⟨((658491261557 : Rat) / 2199023255552), ((658491261559 : Rat) / 2199023255552)⟩, ⟨((295461072057 : Rat) / 274877906944), ((590922144115 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G008082P06AtU_exact : edge q11EdgeS004G008082P06U q11EdgeS004G008082Y = q11EdgeS004G008082P06 := by
  refine q11Edge082_exact q11EdgeS004G008082P06U q11EdgeS004G008082Y q11EdgeS004G008082P06LogArgument q11EdgeS004G008082P06AtanArgument q11EdgeS004G008082P06LogValue q11EdgeS004G008082P06AtanValue q11EdgeS004G008082P06
    q11EdgeS004G008082P06LogArgument_exact q11EdgeS004G008082P06AtanArgument_exact q11EdgeS004G008082P06LogValue_exact q11EdgeS004G008082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P06U = N3.frac (101422382924618379129) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (101422382924618379129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101422382924618379129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P06LogValue.lo = N3.frac (658491261557) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G008082P06LogValue.hi = N3.frac (658491261559) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (658491261557 : Int) * (2199023255552 : Int) = (658491261557 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) = N3.frac (658491261557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (658491261559 : Int) * (2199023255552 : Int) = (658491261559 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) = N3.frac (658491261559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P06AtanValue.lo = N3.frac (295461072057) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G008082P06AtanValue.hi = N3.frac (590922144115) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((658491261557 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1540531993995 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1540531993995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (37591785232726154915759521792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (101422382924618379129 : Int) * (-1540531993995 : Int) * (37591785232726154915759521792000 : Int) = (-31248885160517358274804652266071 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) - (1 : Rat))) = N3.frac (-31248885160517358274804652266071) (37591785232726154915759521792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (293685822130673085279371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (295461072057 : Int) * (293685822130673085279371264 : Int) = (202651440696332804615859375 : Int) * 17094764749675121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.lo) = N3.frac (202651440696332804615859375) (293685822130673085279371264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37591785232726154915759521792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (293685822130673085279371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (37591785232726154915759521792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31248885160517358274804652266071 : Int) * 293685822130673085279371264 + (202651440696332804615859375 : Int) * 37591785232726154915759521792000) * (37591785232726154915759521792000 : Int) = (-5309500751386759283974652266071 : Int) * 37591785232726154915759521792000 * 293685822130673085279371264 := rfl
  have hBridge57 : ((q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.lo)) = N3.frac (-5309500751386759283974652266071) (37591785232726154915759521792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((658491261559 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1540531993993 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1540531993993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (101422382924618379129 : Int) * (-1540531993993 : Int) * (187958926163630774578797608960000 : Int) = (-156244425802383946608174024572097 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) - (1 : Rat))) = N3.frac (-156244425802383946608174024572097) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (590922144115 : Int) * (587371644261346170558742528 : Int) = (405302881393351491264453125 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.hi) = N3.frac (405302881393351491264453125) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-156244425802383946608174024572097 : Int) * 587371644261346170558742528 + (405302881393351491264453125 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (-26547503756511469403549024572097 : Int) * 187958926163630774578797608960000 * 587371644261346170558742528 := rfl
  have hBridge77 : ((q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.hi)) = N3.frac (-26547503756511469403549024572097) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37591785232726154915759521792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-155296104660 : Int) * 37591785232726154915759521792000 ≤ (-5309500751386759283974652266071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22532621260714035410690484731904 rfl
  have hInt80 : (-5309500751386759283974652266071 : Int) * 1099511627776 < ((-155296104660 : Int)+1) * 37591785232726154915759521792000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15059163972012119505069037060095 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.lo))) = N3.frac (-155296104660) 1099511627776 := root129_rdn_cert (-155296104660 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-155296104656 : Int)-1) * 187958926163630774578797608960000 < (-26547503756511469403549024572097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13139792985120735590126586953727 rfl
  have hInt84 : (-26547503756511469403549024572097 : Int) * 1099511627776 ≤ (-155296104656 : Int) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174819133178510038988671022006272 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.hi))) = N3.frac (-155296104656) 1099511627776 := root129_rup_cert (-155296104656 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P06.g.lo = N3.frac (-38824026165) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-155296104660 : Int) * 274877906944 = (-38824026165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.lo))) = q11EdgeS004G008082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P06.g.hi = N3.frac (-9706006541) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-155296104656 : Int) * 68719476736 = (-9706006541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P06AtanValue.hi))) = q11EdgeS004G008082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P06.l.lo = N3.frac (658491261557) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (658491261557 : Int) * 2199023255552 = (658491261557 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.lo) = q11EdgeS004G008082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P06.l.hi = N3.frac (658491261559) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (658491261559 : Int) * 2199023255552 = (658491261559 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P06LogValue.hi) = q11EdgeS004G008082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P06.a.lo = N3.frac (295461072057) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (295461072057 : Int) * 274877906944 = (295461072057 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G008082P06AtanValue.lo = q11EdgeS004G008082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P06.a.hi = N3.frac (590922144115) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (590922144115 : Int) * 549755813888 = (590922144115 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G008082P06AtanValue.hi = q11EdgeS004G008082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P06_exact : edge (q11EdgeS004G008082X - pinnedEdge 6) q11EdgeS004G008082Y = q11EdgeS004G008082P06 := by
  rw [q11EdgeS004G008082P06U_exact]
  exact q11EdgeS004G008082P06AtU_exact

end Li2Lean.P0.Q11Data
end
