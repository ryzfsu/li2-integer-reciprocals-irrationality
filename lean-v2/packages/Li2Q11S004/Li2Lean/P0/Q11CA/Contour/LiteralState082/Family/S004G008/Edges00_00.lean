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
def q11EdgeS004G008082P00U : Rat := ((165527750735900082879 : Rat) / 85473823748375605000)
def q11EdgeS004G008082P00LogArgument : Rat := ((30410214905784435286949278981319068928641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082P00AtanArgument : Rat := ((165527750735900082879 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082P00U_exact : q11EdgeS004G008082X - pinnedEdge 0 = q11EdgeS004G008082P00U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (8 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (165527750735900082879 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 0) = N3.frac (165527750735900082879) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P00U = N3.frac (165527750735900082879) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (165527750735900082879 : Int) * 85473823748375605000 = (165527750735900082879 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 0) = q11EdgeS004G008082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P00LogArgument_exact : q11EdgeS004G008082P00U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P00LogArgument := by
  have hBridge1 : q11EdgeS004G008082P00U = N3.frac (165527750735900082879) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165527750735900082879 : Int) * (165527750735900082879 : Int) * (7305774546168377558641876159116025000000 : Int) = (27399436263686270429097716481319068928641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082P00U * q11EdgeS004G008082P00U) = N3.frac (27399436263686270429097716481319068928641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00U ^ 2) = (q11EdgeS004G008082P00U * q11EdgeS004G008082P00U) := pow_two q11EdgeS004G008082P00U
  have hBridge8 : (q11EdgeS004G008082P00U ^ 2) = N3.frac (27399436263686270429097716481319068928641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((27399436263686270429097716481319068928641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (30410214905784435286949278981319068928641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P00U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (30410214905784435286949278981319068928641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P00LogArgument = N3.frac (30410214905784435286949278981319068928641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30410214905784435286949278981319068928641 : Int) * 7305774546168377558641876159116025000000 = (30410214905784435286949278981319068928641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P00U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P00AtanArgument_exact : q11EdgeS004G008082P00U / q11EdgeS004G008082Y = q11EdgeS004G008082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P00U = N3.frac (165527750735900082879) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165527750735900082879 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (165527750735900082879 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P00U / q11EdgeS004G008082Y) = N3.frac (165527750735900082879) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P00AtanArgument = N3.frac (165527750735900082879) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (165527750735900082879 : Int) * 54870562618750000000 = (165527750735900082879 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P00U / q11EdgeS004G008082Y) = q11EdgeS004G008082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P00LogK : Int := 2
def q11EdgeS004G008082P00LogDown : Rat := ((572088296059 : Rat) / 549755813888)
def q11EdgeS004G008082P00LogUp : Rat := ((1144176592119 : Rat) / 1099511627776)
def q11EdgeS004G008082P00LogY : Rat := ((22332482171 : Rat) / 1121844109947)
theorem q11EdgeS004G008082P00LogK_exact : logRed q11EdgeS004G008082P00LogArgument = q11EdgeS004G008082P00LogK := by
  have hBridge1 : q11EdgeS004G008082P00LogArgument = N3.frac (30410214905784435286949278981319068928641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (74505078852864272365800303332538536961 : Int) * 30410214905784435286949278981319068928641 + (-310126660105642882296961885943248766714 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P00LogArgument.num = (30410214905784435286949278981319068928641 : Int) ∧ q11EdgeS004G008082P00LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (74505078852864272365800303332538536961) (-310126660105642882296961885943248766714) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 30410214905784435286949278981319068928641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30410214905784435286949278981319068928641 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30410214905784435286949278981319068928641 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (30410214905784435286949278981319068928641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (30410214905784435286949278981319068928641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P00LogArgument / pow2z (2 : Int)) = N3.frac (30410214905784435286949278981319068928641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (30410214905784435286949278981319068928641 : Int) * 3 ≤ (4 : Int) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25661748021340735077422181601899193214077 rfl
  have hBridge42 : (q11EdgeS004G008082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29223098184673510234567504636464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29223098184673510234567504636464099999999 rfl
  have hInt45 : (2 : Int) * 29223098184673510234567504636464100000000 ≤ (30410214905784435286949278981319068928641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32784448348006285391712827671029006785923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30410214905784435286949278981319068928641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G008082P00LogDown_exact : rdn (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK) = q11EdgeS004G008082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogArgument = N3.frac (30410214905784435286949278981319068928641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30410214905784435286949278981319068928641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (30410214905784435286949278981319068928641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK) = N3.frac (30410214905784435286949278981319068928641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29223098184673510234567504636464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1144176592118 : Int) * 29223098184673510234567504636464100000000 ≤ (30410214905784435286949278981319068928641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7573761862493125327014157908846497532416 rfl
  have hInt18 : (30410214905784435286949278981319068928641 : Int) * 1099511627776 < ((1144176592118 : Int)+1) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21649336322180384907553346727617602467583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK)) = N3.frac (1144176592118) 1099511627776 := root129_rdn_cert (1144176592118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P00LogDown = N3.frac (572088296059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144176592118 : Int) * 549755813888 = (572088296059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK)) = q11EdgeS004G008082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P00LogUp_exact : rup (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK) = q11EdgeS004G008082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogArgument = N3.frac (30410214905784435286949278981319068928641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30410214905784435286949278981319068928641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (30410214905784435286949278981319068928641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK) = N3.frac (30410214905784435286949278981319068928641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29223098184673510234567504636464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1144176592119 : Int)-1) * 29223098184673510234567504636464100000000 < (30410214905784435286949278981319068928641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7573761862493125327014157908846497532415 rfl
  have hInt18 : (30410214905784435286949278981319068928641 : Int) * 1099511627776 ≤ (1144176592119 : Int) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21649336322180384907553346727617602467584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK)) = N3.frac (1144176592119) 1099511627776 := root129_rup_cert (1144176592119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P00LogUp = N3.frac (1144176592119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144176592119 : Int) * 1099511627776 = (1144176592119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P00LogArgument / pow2z q11EdgeS004G008082P00LogK)) = q11EdgeS004G008082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P00LogY_exact : logCoordinate q11EdgeS004G008082P00LogDown = q11EdgeS004G008082P00LogY := by
  have hBridge1 : q11EdgeS004G008082P00LogDown = N3.frac (572088296059) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((572088296059 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (22332482171 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P00LogDown - (1 : Rat)) = N3.frac (22332482171) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((572088296059 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1121844109947 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P00LogDown + (1 : Rat)) = N3.frac (1121844109947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22332482171 : Int) * 549755813888 * (1121844109947 : Int) = (22332482171 : Int) * 549755813888 * (1121844109947 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P00LogDown - (1 : Rat)) / (q11EdgeS004G008082P00LogDown + (1 : Rat))) = N3.frac (22332482171) (1121844109947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P00LogDown = ((q11EdgeS004G008082P00LogDown - (1 : Rat)) / (q11EdgeS004G008082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P00LogDown = N3.frac (22332482171) (1121844109947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt23 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22332482171 : Int) * 1121844109947 = (22332482171 : Int) * 1121844109947 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P00LogDown = q11EdgeS004G008082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P00LogH0 : Rat := ((405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436 : Rat) / 405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955)
def q11EdgeS004G008082P00LogH1 : Rat := ((107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641 : Rat) / 321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995)
def q11EdgeS004G008082P00LogH2 : Rat := ((51178493245661050835340455062126865578168706243718077060348110818735746336 : Rat) / 255820031078685053379631823540501340301056580332319750065146451244495911555)
def q11EdgeS004G008082P00LogH3 : Rat := ((5809454584659976142987975866904445152665239722605 : Rat) / 40653647656325528714924568291485405614119516935679)
def q11EdgeS004G008082P00LogH4 : Rat := ((512902405003326117171484 : Rat) / 4614625425750180955923633)
def q11EdgeS004G008082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P00LogP1 : Rat := ((498739759918032873241 : Rat) / 1258534207022776624342809)
def q11EdgeS004G008082P00LogP2 : Rat := ((248741348123097069751372134189125973844081 : Rat) / 1583908350246449170711346816551379439511150010481)
def q11EdgeS004G008082P00LogP3 : Rat := ((124057200244601269412692153624200298467502788983062894171136521 : Rat) / 1993402839574169247114014209406503950397843483108985065442699620086981129)
def q11EdgeS004G008082P00LogP4 : Rat := ((61872258266095766144765547597054339810051181662251997357057282460180010544098734561 : Rat) / 2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361)
def q11EdgeS004G008082P00LogP5 : Rat := ((30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201 : Rat) / 3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049)
def q11EdgeS004G008082P00LogP6 : Rat := ((15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441 : Rat) / 3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641)
theorem q11EdgeS004G008082P00LogH6_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 6 0 = q11EdgeS004G008082P00LogH6 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P00LogH5_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 5 1 = q11EdgeS004G008082P00LogH5 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498739759918032873241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1258534207022776624342809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH6)) = q11EdgeS004G008082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 5 0 q11EdgeS004G008082P00LogH6 q11EdgeS004G008082P00LogH5 q11EdgeS004G008082P00LogH6_exact hBridge32
theorem q11EdgeS004G008082P00LogH4_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 4 2 = q11EdgeS004G008082P00LogH4 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH4 = N3.frac (512902405003326117171484) (4614625425750180955923633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13843876277250542867770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498739759918032873241 : Int) * (1 : Int) * (13843876277250542867770899 : Int) = (498739759918032873241 : Int) * 1258534207022776624342809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH5) = N3.frac (498739759918032873241) (13843876277250542867770899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13843876277250542867770899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4614625425750180955923633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13843876277250542867770899 + (498739759918032873241 : Int) * 9) * (4614625425750180955923633 : Int) = (512902405003326117171484 : Int) * 9 * 13843876277250542867770899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH5)) = N3.frac (512902405003326117171484) (4614625425750180955923633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4614625425750180955923633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4614625425750180955923633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (512902405003326117171484 : Int) * 4614625425750180955923633 = (512902405003326117171484 : Int) * 4614625425750180955923633 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH5)) = q11EdgeS004G008082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 4 1 q11EdgeS004G008082P00LogH5 q11EdgeS004G008082P00LogH4 q11EdgeS004G008082P00LogH5_exact hBridge32
theorem q11EdgeS004G008082P00LogH3_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 3 3 = q11EdgeS004G008082P00LogH3 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH3 = N3.frac (5809454584659976142987975866904445152665239722605) (40653647656325528714924568291485405614119516935679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P00LogH4 = N3.frac (512902405003326117171484) (4614625425750180955923633) := rfl
  have hInt19 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4614625425750180955923633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5807663950903646959274938327355057944874216705097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498739759918032873241 : Int) * (512902405003326117171484 : Int) * (5807663950903646959274938327355057944874216705097 : Int) = (255804822332740530433934221341029684431859644 : Int) * 1258534207022776624342809 * 4614625425750180955923633 := rfl
  have hBridge23 : ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH4) = N3.frac (255804822332740530433934221341029684431859644) (5807663950903646959274938327355057944874216705097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5807663950903646959274938327355057944874216705097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40653647656325528714924568291485405614119516935679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5807663950903646959274938327355057944874216705097 + (255804822332740530433934221341029684431859644 : Int) * 7) * (40653647656325528714924568291485405614119516935679 : Int) = (5809454584659976142987975866904445152665239722605 : Int) * 7 * 5807663950903646959274938327355057944874216705097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH4)) = N3.frac (5809454584659976142987975866904445152665239722605) (40653647656325528714924568291485405614119516935679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40653647656325528714924568291485405614119516935679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40653647656325528714924568291485405614119516935679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5809454584659976142987975866904445152665239722605 : Int) * 40653647656325528714924568291485405614119516935679 = (5809454584659976142987975866904445152665239722605 : Int) * 40653647656325528714924568291485405614119516935679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH4)) = q11EdgeS004G008082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 3 2 q11EdgeS004G008082P00LogH4 q11EdgeS004G008082P00LogH3 q11EdgeS004G008082P00LogH4_exact hBridge32
theorem q11EdgeS004G008082P00LogH2_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 2 4 = q11EdgeS004G008082P00LogH2 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH2 = N3.frac (51178493245661050835340455062126865578168706243718077060348110818735746336) (255820031078685053379631823540501340301056580332319750065146451244495911555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P00LogH3 = N3.frac (5809454584659976142987975866904445152665239722605) (40653647656325528714924568291485405614119516935679) := rfl
  have hInt19 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40653647656325528714924568291485405614119516935679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51164006215737010675926364708100268060211316066463950013029290248899182311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498739759918032873241 : Int) * (5809454584659976142987975866904445152665239722605 : Int) * (51164006215737010675926364708100268060211316066463950013029290248899182311 : Int) = (2897405984808031882818070805319503591478035450825409463764113967312805 : Int) * 1258534207022776624342809 * 40653647656325528714924568291485405614119516935679 := rfl
  have hBridge23 : ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH3) = N3.frac (2897405984808031882818070805319503591478035450825409463764113967312805) (51164006215737010675926364708100268060211316066463950013029290248899182311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51164006215737010675926364708100268060211316066463950013029290248899182311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255820031078685053379631823540501340301056580332319750065146451244495911555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51164006215737010675926364708100268060211316066463950013029290248899182311 + (2897405984808031882818070805319503591478035450825409463764113967312805 : Int) * 5) * (255820031078685053379631823540501340301056580332319750065146451244495911555 : Int) = (51178493245661050835340455062126865578168706243718077060348110818735746336 : Int) * 5 * 51164006215737010675926364708100268060211316066463950013029290248899182311 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH3)) = N3.frac (51178493245661050835340455062126865578168706243718077060348110818735746336) (255820031078685053379631823540501340301056580332319750065146451244495911555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255820031078685053379631823540501340301056580332319750065146451244495911555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255820031078685053379631823540501340301056580332319750065146451244495911555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51178493245661050835340455062126865578168706243718077060348110818735746336 : Int) * 255820031078685053379631823540501340301056580332319750065146451244495911555 = (51178493245661050835340455062126865578168706243718077060348110818735746336 : Int) * 255820031078685053379631823540501340301056580332319750065146451244495911555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH3)) = q11EdgeS004G008082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 2 3 q11EdgeS004G008082P00LogH3 q11EdgeS004G008082P00LogH2 q11EdgeS004G008082P00LogH3_exact hBridge32
theorem q11EdgeS004G008082P00LogH1_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 1 5 = q11EdgeS004G008082P00LogH1 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH1 = N3.frac (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641) (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P00LogH2 = N3.frac (51178493245661050835340455062126865578168706243718077060348110818735746336) (255820031078685053379631823540501340301056580332319750065146451244495911555) := rfl
  have hInt19 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (255820031078685053379631823540501340301056580332319750065146451244495911555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498739759918032873241 : Int) * (51178493245661050835340455062126865578168706243718077060348110818735746336 : Int) * (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) = (25524749434307659491763773395406444111010025780517347092973647936324385938892027167952618194976 : Int) * 1258534207022776624342809 * 255820031078685053379631823540501340301056580332319750065146451244495911555 := rfl
  have hBridge23 : ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH2) = N3.frac (25524749434307659491763773395406444111010025780517347092973647936324385938892027167952618194976) (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 + (25524749434307659491763773395406444111010025780517347092973647936324385938892027167952618194976 : Int) * 3) * (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) = (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641 : Int) * 3 * 321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH2)) = N3.frac (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641) (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641 : Int) * 321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 = (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641 : Int) * 321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH2)) = q11EdgeS004G008082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 1 4 q11EdgeS004G008082P00LogH2 q11EdgeS004G008082P00LogH1 q11EdgeS004G008082P00LogH2_exact hBridge32
theorem q11EdgeS004G008082P00LogH0_exact : hsum (q11EdgeS004G008082P00LogY ^ 2) 0 6 = q11EdgeS004G008082P00LogH0 := by
  have hBridge1 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt2 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge6 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge8 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P00LogH0 = N3.frac (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436) (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P00LogH1 = N3.frac (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641) (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995) := rfl
  have hInt19 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (498739759918032873241 : Int) * (107344944734152629327869277073665251265931656087879440553392051847271605248814581072734582372947641 : Int) * (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) = (53537191965125789462388346434522707731431638102423325817747010976865905635420112672985193655107819252779833697682974481 : Int) * 1258534207022776624342809 * 321958259954154965005132539900809534465461938186296769618897234598005842588627067136699889264257995 := rfl
  have hBridge23 : ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH1) = N3.frac (53537191965125789462388346434522707731431638102423325817747010976865905635420112672985193655107819252779833697682974481) (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 + (53537191965125789462388346434522707731431638102423325817747010976865905635420112672985193655107819252779833697682974481 : Int) * 1) * (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) = (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436 : Int) * 1 * 405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH1)) = N3.frac (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436) (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436 : Int) * 405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 = (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436 : Int) * 405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P00LogY ^ 2) * q11EdgeS004G008082P00LogH1)) = q11EdgeS004G008082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 0 5 q11EdgeS004G008082P00LogH1 q11EdgeS004G008082P00LogH0 q11EdgeS004G008082P00LogH1_exact hBridge32
theorem q11EdgeS004G008082P00LogP0_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P00LogP0 := by
  have hBridge1 : q11EdgeS004G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P00LogP1_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P00LogP1 := by
  have hBridge1 : q11EdgeS004G008082P00LogP1 = N3.frac (498739759918032873241) (1258534207022776624342809) := rfl
  have hBridge2 : q11EdgeS004G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt4 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge8 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge10 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (498739759918032873241 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1 * 1258534207022776624342809 := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogP0 * (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (498739759918032873241 : Int) * 1258534207022776624342809 = (498739759918032873241 : Int) * 1258534207022776624342809 := rfl
  have hBridge19 : (q11EdgeS004G008082P00LogP0 * (q11EdgeS004G008082P00LogY ^ 2)) = q11EdgeS004G008082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 0 q11EdgeS004G008082P00LogP0 q11EdgeS004G008082P00LogP1 q11EdgeS004G008082P00LogP0_exact hBridge19
theorem q11EdgeS004G008082P00LogP2_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P00LogP2 := by
  have hBridge1 : q11EdgeS004G008082P00LogP2 = N3.frac (248741348123097069751372134189125973844081) (1583908350246449170711346816551379439511150010481) := rfl
  have hBridge2 : q11EdgeS004G008082P00LogP1 = N3.frac (498739759918032873241) (1258534207022776624342809) := rfl
  have hBridge3 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt4 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge8 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge10 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge9.trans hBridge8
  have hInt11 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1583908350246449170711346816551379439511150010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (498739759918032873241 : Int) * (498739759918032873241 : Int) * (1583908350246449170711346816551379439511150010481 : Int) = (248741348123097069751372134189125973844081 : Int) * 1258534207022776624342809 * 1258534207022776624342809 := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogP1 * (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (248741348123097069751372134189125973844081) (1583908350246449170711346816551379439511150010481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1583908350246449170711346816551379439511150010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1583908350246449170711346816551379439511150010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (248741348123097069751372134189125973844081 : Int) * 1583908350246449170711346816551379439511150010481 = (248741348123097069751372134189125973844081 : Int) * 1583908350246449170711346816551379439511150010481 := rfl
  have hBridge19 : (q11EdgeS004G008082P00LogP1 * (q11EdgeS004G008082P00LogY ^ 2)) = q11EdgeS004G008082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 1 q11EdgeS004G008082P00LogP1 q11EdgeS004G008082P00LogP2 q11EdgeS004G008082P00LogP1_exact hBridge19
theorem q11EdgeS004G008082P00LogP3_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P00LogP3 := by
  have hBridge1 : q11EdgeS004G008082P00LogP3 = N3.frac (124057200244601269412692153624200298467502788983062894171136521) (1993402839574169247114014209406503950397843483108985065442699620086981129) := rfl
  have hBridge2 : q11EdgeS004G008082P00LogP2 = N3.frac (248741348123097069751372134189125973844081) (1583908350246449170711346816551379439511150010481) := rfl
  have hBridge3 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt4 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge8 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge10 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge9.trans hBridge8
  have hInt11 : (1583908350246449170711346816551379439511150010481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1993402839574169247114014209406503950397843483108985065442699620086981129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248741348123097069751372134189125973844081 : Int) * (498739759918032873241 : Int) * (1993402839574169247114014209406503950397843483108985065442699620086981129 : Int) = (124057200244601269412692153624200298467502788983062894171136521 : Int) * 1583908350246449170711346816551379439511150010481 * 1258534207022776624342809 := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogP2 * (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (124057200244601269412692153624200298467502788983062894171136521) (1993402839574169247114014209406503950397843483108985065442699620086981129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1993402839574169247114014209406503950397843483108985065442699620086981129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1993402839574169247114014209406503950397843483108985065442699620086981129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124057200244601269412692153624200298467502788983062894171136521 : Int) * 1993402839574169247114014209406503950397843483108985065442699620086981129 = (124057200244601269412692153624200298467502788983062894171136521 : Int) * 1993402839574169247114014209406503950397843483108985065442699620086981129 := rfl
  have hBridge19 : (q11EdgeS004G008082P00LogP2 * (q11EdgeS004G008082P00LogY ^ 2)) = q11EdgeS004G008082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 2 q11EdgeS004G008082P00LogP2 q11EdgeS004G008082P00LogP3 q11EdgeS004G008082P00LogP2_exact hBridge19
theorem q11EdgeS004G008082P00LogP4_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P00LogP4 := by
  have hBridge1 : q11EdgeS004G008082P00LogP4 = N3.frac (61872258266095766144765547597054339810051181662251997357057282460180010544098734561) (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361) := rfl
  have hBridge2 : q11EdgeS004G008082P00LogP3 = N3.frac (124057200244601269412692153624200298467502788983062894171136521) (1993402839574169247114014209406503950397843483108985065442699620086981129) := rfl
  have hBridge3 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt4 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge8 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge10 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge9.trans hBridge8
  have hInt11 : (1993402839574169247114014209406503950397843483108985065442699620086981129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124057200244601269412692153624200298467502788983062894171136521 : Int) * (498739759918032873241 : Int) * (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 : Int) = (61872258266095766144765547597054339810051181662251997357057282460180010544098734561 : Int) * 1993402839574169247114014209406503950397843483108985065442699620086981129 * 1258534207022776624342809 := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogP3 * (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (61872258266095766144765547597054339810051181662251997357057282460180010544098734561) (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61872258266095766144765547597054339810051181662251997357057282460180010544098734561 : Int) * 2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 = (61872258266095766144765547597054339810051181662251997357057282460180010544098734561 : Int) * 2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 := rfl
  have hBridge19 : (q11EdgeS004G008082P00LogP3 * (q11EdgeS004G008082P00LogY ^ 2)) = q11EdgeS004G008082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 3 q11EdgeS004G008082P00LogP3 q11EdgeS004G008082P00LogP4 q11EdgeS004G008082P00LogP3_exact hBridge19
theorem q11EdgeS004G008082P00LogP5_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P00LogP5 := by
  have hBridge1 : q11EdgeS004G008082P00LogP5 = N3.frac (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201) (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049) := rfl
  have hBridge2 : q11EdgeS004G008082P00LogP4 = N3.frac (61872258266095766144765547597054339810051181662251997357057282460180010544098734561) (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361) := rfl
  have hBridge3 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt4 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge8 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge10 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge9.trans hBridge8
  have hInt11 : (2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61872258266095766144765547597054339810051181662251997357057282460180010544098734561 : Int) * (498739759918032873241 : Int) * (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 : Int) = (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201 : Int) * 2508765661980428298741292518707606762068534583269844958069329100763681890300990133532726409851361 * 1258534207022776624342809 := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogP4 * (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201) (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201 : Int) * 3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 = (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201 : Int) * 3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 := rfl
  have hBridge19 : (q11EdgeS004G008082P00LogP4 * (q11EdgeS004G008082P00LogY ^ 2)) = q11EdgeS004G008082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 4 q11EdgeS004G008082P00LogP4 q11EdgeS004G008082P00LogP5 q11EdgeS004G008082P00LogP4_exact hBridge19
theorem q11EdgeS004G008082P00LogP6_exact : (q11EdgeS004G008082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P00LogP6 := by
  have hBridge1 : q11EdgeS004G008082P00LogP6 = N3.frac (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441) (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641) := rfl
  have hBridge2 : q11EdgeS004G008082P00LogP5 = N3.frac (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201) (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049) := rfl
  have hBridge3 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hInt4 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge8 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge10 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge9.trans hBridge8
  have hInt11 : (3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30858155233219127307893837249202239759599571003726437031791837567675540760923629997030747824827018782201 : Int) * (498739759918032873241 : Int) * (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 : Int) = (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441 : Int) * 3157367403006509591523798436723949278803580723612718232248817571956036637301358743995125865001616431824001753219999213049 * 1258534207022776624342809 := rfl
  have hBridge15 : (q11EdgeS004G008082P00LogP5 * (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441) (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441 : Int) * 3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 = (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441 : Int) * 3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 := rfl
  have hBridge19 : (q11EdgeS004G008082P00LogP5 * (q11EdgeS004G008082P00LogY ^ 2)) = q11EdgeS004G008082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00LogY ^ 2) 5 q11EdgeS004G008082P00LogP5 q11EdgeS004G008082P00LogP6 q11EdgeS004G008082P00LogP5_exact hBridge19
def q11EdgeS004G008082P00LogPositive : QI := ⟨((392007093789 : Rat) / 274877906944), ((784014187579 : Rat) / 549755813888)⟩
theorem q11EdgeS004G008082P00LogPositive_exact : logPos q11EdgeS004G008082P00LogArgument q11EdgeS004G008082P00LogK = q11EdgeS004G008082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P00LogArgument q11EdgeS004G008082P00LogK q11EdgeS004G008082P00LogDown q11EdgeS004G008082P00LogUp q11EdgeS004G008082P00LogY q11EdgeS004G008082P00LogH0 q11EdgeS004G008082P00LogP6 q11EdgeS004G008082P00LogPositive
    q11EdgeS004G008082P00LogDown_exact q11EdgeS004G008082P00LogUp_exact q11EdgeS004G008082P00LogY_exact q11EdgeS004G008082P00LogH0_exact q11EdgeS004G008082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P00LogDown = N3.frac (572088296059) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082P00LogUp = N3.frac (1144176592119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P00LogY = N3.frac (22332482171) (1121844109947) := rfl
  have hBridge7 : q11EdgeS004G008082P00LogH0 = N3.frac (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436) (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955) := rfl
  have hBridge8 : q11EdgeS004G008082P00LogP6 = N3.frac (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441) (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (572088296059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572088296058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1121844109947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121844109946 rfl
  have hInt15 : (0 : Int) * 1121844109947 ≤ (22332482171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22332482171 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G008082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22332482171 : Int) * (405249020577800523368349854392674680154190957835067929797749335412001567692643125592047471202195883236666338163597581982436 : Int) * (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) = (9050216526868942306518141988914853327546597096781067300782116669015623949920002210150113970008675498432448770514399880841462805148556 : Int) * 1121844109947 * 405195483385835397578887466046240157446459526196965506471931588401024701787007705479374486008540775417413558329899899007955 := rfl
  have hBridge21 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0) = N3.frac (9050216526868942306518141988914853327546597096781067300782116669015623949920002210150113970008675498432448770514399880841462805148556) (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9050216526868942306518141988914853327546597096781067300782116669015623949920002210150113970008675498432448770514399880841462805148556 : Int) * (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) = (18100433053737884613036283977829706655093194193562134601564233338031247899840004420300227940017350996864897541028799761682925610297112 : Int) * 1 * 454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) = N3.frac (18100433053737884613036283977829706655093194193562134601564233338031247899840004420300227940017350996864897541028799761682925610297112) (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4457821323012714087870283918984956840003381761021735832961333127488511210288136549213016004582113476033511644027521252657579690381122020847755038680102434027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22332482171 : Int) * (15390188932529097259398247079476692670044871880499674587346507712917169694162069312513417388889715288372259235991256819983441 : Int) * (4457821323012714087870283918984956840003381761021735832961333127488511210288136549213016004582113476033511644027521252657579690381122020847755038680102434027 : Int) = (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * 1121844109947 * 3973654880822361135856807287766004874113017377565699171850458958684184324949032640939136128772729119073831289570557455620834195518507676802114641 := rfl
  have hBridge31 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) = N3.frac (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411) (4457821323012714087870283918984956840003381761021735832961333127488511210288136549213016004582113476033511644027521252657579690381122020847755038680102434027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1121844109947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22332482171 : Int) * (22332482171 : Int) * (1258534207022776624342809 : Int) = (498739759918032873241 : Int) * 1121844109947 * 1121844109947 := rfl
  have hBridge36 : (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) = N3.frac (498739759918032873241) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G008082P00LogY ^ 2) = (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogY) := pow_two q11EdgeS004G008082P00LogY
  have hBridge38 : (q11EdgeS004G008082P00LogY ^ 2) = N3.frac (498739759918032873241) (1258534207022776624342809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1258534207022776624342809 - (498739759918032873241 : Int) * 1) * (1258534207022776624342809 : Int) = (1258035467262858591469568 : Int) * 1 * 1258534207022776624342809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2)) = N3.frac (1258035467262858591469568) (1258534207022776624342809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4457821323012714087870283918984956840003381761021735832961333127488511210288136549213016004582113476033511644027521252657579690381122020847755038680102434027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1258534207022776624342809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4456054749864371674859727743013910653033152846330783232483943727052673373304652761763004635838886080691647367396471131214292715672552451569279044286523899904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1258035467262858591469568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * 1258534207022776624342809 * (4456054749864371674859727743013910653033152846330783232483943727052673373304652761763004635838886080691647367396471131214292715672552451569279044286523899904 : Int) = (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * 4457821323012714087870283918984956840003381761021735832961333127488511210288136549213016004582113476033511644027521252657579690381122020847755038680102434027 * (1258035467262858591469568 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))) = N3.frac (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411) (4456054749864371674859727743013910653033152846330783232483943727052673373304652761763004635838886080691647367396471131214292715672552451569279044286523899904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4456054749864371674859727743013910653033152846330783232483943727052673373304652761763004635838886080691647367396471131214292715672552451569279044286523899904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * (2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 : Int) = (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * 1 * 4456054749864371674859727743013910653033152846330783232483943727052673373304652761763004635838886080691647367396471131214292715672552451569279044286523899904 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2)))) = N3.frac (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411) (2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G008082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G008082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G008082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1144176592119 : Int) * 549755813888 - (572088296059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G008082P00LogUp - q11EdgeS004G008082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1144176592118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (572088296059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1144176592118 : Int) = (1 : Int) * 1099511627776 * (572088296059 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G008082P00LogUp - q11EdgeS004G008082P00LogDown) / q11EdgeS004G008082P00LogDown) = N3.frac (1) (1144176592118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((18100433053737884613036283977829706655093194193562134601564233338031247899840004420300227940017350996864897541028799761682925610297112 : Int) * 2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 - (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * 454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385) * (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) = (4879497161661263593319946634733328803866707333389053100542270608493277969912892380494641390801323293186270050313410996832826514063491155693945205889771889027 : Int) * 454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 * 2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) = N3.frac (4879497161661263593319946634733328803866707333389053100542270608493277969912892380494641390801323293186270050313410996832826514063491155693945205889771889027) (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G008082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4879497161661263593319946634733328803866707333389053100542270608493277969912892380494641390801323293186270050313410996832826514063491155693945205889771889027 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360) * (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 : Int) = (16666230717427210774032944590026340395160412357463254029200780573336295570774096720666776661781237164096410401787441840644887708713546598496574064441006441854480247691258899 : Int) * 122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogK : Rat) * L2.lo)) = N3.frac (16666230717427210774032944590026340395160412357463254029200780573336295570774096720666776661781237164096410401787441840644887708713546598496574064441006441854480247691258899) (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((18100433053737884613036283977829706655093194193562134601564233338031247899840004420300227940017350996864897541028799761682925610297112 : Int) * 2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 + (343701119944027586484236315091066059063823487041238225293217665697836678594655935706172121035660940162839602998764824444162352647730411 : Int) * 454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385) * (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) = (4879497161661263593357753757927171838379973328049070367039291192067814174695146323721403425446735446113948983627333700250738870393355286382803064681022234237 : Int) * 454566166413526937583933888065118472576332531472794098420264160927621505479006759721939585222552030838405530749416720000184465247628385 * 2228027374932185837429863871506955326516576423165391616241971863526336686652326380881502317919443040345823683698235565607146357836276225784639522143261949952 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) = N3.frac (4879497161661263593357753757927171838379973328049070367039291192067814174695146323721403425446735446113948983627333700250738870393355286382803064681022234237) (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1144176592118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4879497161661263593357753757927171838379973328049070367039291192067814174695146323721403425446735446113948983627333700250738870393355286382803064681022234237 : Int) * 1144176592118 + (1 : Int) * 122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360) * (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) = (4879497161768363761693160851446058017356840540378075409487558604170589388493455739351956230799073397504230081909902946350172955886916779898093347934213381757 : Int) * 122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 * 1144176592118 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogUp - q11EdgeS004G008082P00LogDown) / q11EdgeS004G008082P00LogDown)) = N3.frac (4879497161768363761693160851446058017356840540378075409487558604170589388493455739351956230799073397504230081909902946350172955886916779898093347934213381757) (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G008082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4879497161768363761693160851446058017356840540378075409487558604170589388493455739351956230799073397504230081909902946350172955886916779898093347934213381757 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360) * (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 : Int) = (16666230717437424642042349461771952506786791201996677204522560911835889734322297353128821556527016774369287645455772098437874296908415786463963575683532675295481219240842221 : Int) * 122541505621270221058642512932882542958411703274096538893308452493948517765877950948482627485569367219020302603402956108393049680995192418155173717879407247360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogUp - q11EdgeS004G008082P00LogDown) / q11EdgeS004G008082P00LogDown)) + ((q11EdgeS004G008082P00LogK : Rat) * L2.hi)) = N3.frac (16666230717437424642042349461771952506786791201996677204522560911835889734322297353128821556527016774369287645455772098437874296908415786463963575683532675295481219240842221) (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1568028375156 : Int) * 11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 ≤ (16666230717427210774032944590026340395160412357463254029200780573336295570774096720666776661781237164096410401787441840644887708713546598496574064441006441854480247691258899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11455597279419523331728482236646775091992965358781313709719230174700707477068197071053809436127930700117841445362541449463343960186154139818128947809857257455737926135578624 rfl
  have hInt114 : (16666230717427210774032944590026340395160412357463254029200780573336295570774096720666776661781237164096410401787441840644887708713546598496574064441006441854480247691258899 : Int) * 1099511627776 < ((1568028375156 : Int)+1) * 11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230871381056228646062589934839368302325777705536059460495275258758433087457211764212554421672492656798615025451491687704877483085024336339552871903678742544262073864421375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogK : Rat) * L2.lo))) = N3.frac (1568028375156) 1099511627776 := root129_rdn_cert (1568028375156 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1568028375158 : Int)-1) * 11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 < (16666230717437424642042349461771952506786791201996677204522560911835889734322297353128821556527016774369287645455772098437874296908415786463963575683532675295481219240842221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10999395259853734763979893504981049791068377029957273109505785019512808146718476995310174575609657071995376180468901134972328870326729975359518373193465144735561392897130495 rfl
  have hInt118 : (16666230717437424642042349461771952506786791201996677204522560911835889734322297353128821556527016774369287645455772098437874296908415786463963575683532675295481219240842221 : Int) * 1099511627776 ≤ (1568028375158 : Int) * 11686468660475751977791072171486143394318743064317373170214505433459140564525408835266363857800423356916456470814033137168221443271178476157681819713536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687073400622017213811178666505093603250366034360100060708720413946332417806931839956189282190766284921080290345132002195892572944448500798163446520070855264438607102869504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogUp - q11EdgeS004G008082P00LogDown) / q11EdgeS004G008082P00LogDown)) + ((q11EdgeS004G008082P00LogK : Rat) * L2.hi))) = N3.frac (1568028375158) 1099511627776 := root129_rup_cert (1568028375158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G008082P00LogPositive.lo = N3.frac (392007093789) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G008082P00LogPositive.hi = N3.frac (784014187579) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1568028375156 : Int) * 274877906944 = (392007093789 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogK : Rat) * L2.lo))) = q11EdgeS004G008082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1568028375158 : Int) * 549755813888 = (784014187579 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P00LogY * q11EdgeS004G008082P00LogP6) / ((1 : Rat) - (q11EdgeS004G008082P00LogY ^ 2))))) + ((q11EdgeS004G008082P00LogUp - q11EdgeS004G008082P00LogDown) / q11EdgeS004G008082P00LogDown)) + ((q11EdgeS004G008082P00LogK : Rat) * L2.hi))) = q11EdgeS004G008082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G008082P00LogValue : QI := ⟨((392007093789 : Rat) / 274877906944), ((784014187579 : Rat) / 549755813888)⟩
theorem q11EdgeS004G008082P00LogValue_exact : logI q11EdgeS004G008082P00LogArgument = q11EdgeS004G008082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P00LogArgument q11EdgeS004G008082P00LogK q11EdgeS004G008082P00LogPositive q11EdgeS004G008082P00LogValue q11EdgeS004G008082P00LogK_exact q11EdgeS004G008082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P00LogArgument = N3.frac (30410214905784435286949278981319068928641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (30410214905784435286949278981319068928641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30410214905784435286949278981319068928640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P00LogPositive.lo = N3.frac (392007093789) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G008082P00LogPositive.hi = N3.frac (784014187579) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G008082P00LogValue.lo = N3.frac (392007093789) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G008082P00LogValue.hi = N3.frac (784014187579) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (392007093789 : Int) * 274877906944 = (392007093789 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G008082P00LogPositive.lo = q11EdgeS004G008082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (784014187579 : Int) * 549755813888 = (784014187579 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G008082P00LogPositive.hi = q11EdgeS004G008082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P00AtanMagnitude : Rat := ((165527750735900082879 : Rat) / 54870562618750000000)
def q11EdgeS004G008082P00AtanReduced : Rat := ((54870562618750000000 : Rat) / 165527750735900082879)
def q11EdgeS004G008082P00AtanRatio : Rat := ((53954499739099917121 : Rat) / 716981565562350331516)
def q11EdgeS004G008082P00AtanDown : Rat := ((82740760269 : Rat) / 1099511627776)
def q11EdgeS004G008082P00AtanUp : Rat := ((41370380135 : Rat) / 549755813888)
def q11EdgeS004G008082P00AtanIndex : Nat := 1
theorem q11EdgeS004G008082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P00AtanArgument = q11EdgeS004G008082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P00AtanArgument = N3.frac (165527750735900082879) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (165527750735900082879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165527750735900082879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P00AtanMagnitude = N3.frac (165527750735900082879) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (165527750735900082879 : Int) * 54870562618750000000 = (165527750735900082879 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082P00AtanArgument = q11EdgeS004G008082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P00AtanMagnitude = q11EdgeS004G008082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P00AtanMagnitude = N3.frac (165527750735900082879) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (165527750735900082879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110657188117150082878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (165527750735900082879 : Int) = (54870562618750000000 : Int) * 1 * (165527750735900082879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P00AtanMagnitude) = N3.frac (54870562618750000000) (165527750735900082879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P00AtanReduced = N3.frac (54870562618750000000) (165527750735900082879) := rfl
  have hInt14 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 165527750735900082879 = (54870562618750000000 : Int) * 165527750735900082879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P00AtanMagnitude) = q11EdgeS004G008082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P00AtanIndex_exact : atIdx q11EdgeS004G008082P00AtanReduced = q11EdgeS004G008082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P00AtanReduced = N3.frac (54870562618750000000) (165527750735900082879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (165527750735900082879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165527750735900082878 rfl
  have hInt12 : (1 : Int) * 165527750735900082879 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273436750214099917121 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (165527750735900082879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165527750735900082878 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54870562618750000000 : Int) * 8 < (3 : Int) * 165527750735900082879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57618751257700248636 rfl
  have hBridge25 : q11EdgeS004G008082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082P00AtanIndex]
theorem q11EdgeS004G008082P00AtanRatio_exact : (q11EdgeS004G008082P00AtanReduced - (q11EdgeS004G008082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P00AtanReduced * ((q11EdgeS004G008082P00AtanIndex : Rat) / 4)) = q11EdgeS004G008082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P00AtanReduced = N3.frac (54870562618750000000) (165527750735900082879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (662111002943600331516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 4 - (1 : Int) * 165527750735900082879) * (662111002943600331516 : Int) = (53954499739099917121 : Int) * 165527750735900082879 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082P00AtanReduced - ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (53954499739099917121) (662111002943600331516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (165527750735900082879 : Int) = (13717640654687500000 : Int) * 165527750735900082879 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082P00AtanReduced * ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (13717640654687500000) (165527750735900082879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 165527750735900082879 + (13717640654687500000 : Int) * 1) * (165527750735900082879 : Int) = (179245391390587582879 : Int) * 1 * 165527750735900082879 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P00AtanReduced * ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (179245391390587582879) (165527750735900082879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (662111002943600331516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (165527750735900082879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716981565562350331516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179245391390587582879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53954499739099917121 : Int) * 165527750735900082879 * (716981565562350331516 : Int) = (53954499739099917121 : Int) * 662111002943600331516 * (179245391390587582879 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P00AtanReduced - ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P00AtanReduced * ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53954499739099917121) (716981565562350331516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P00AtanRatio = N3.frac (53954499739099917121) (716981565562350331516) := rfl
  have hInt35 : (716981565562350331516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (716981565562350331516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53954499739099917121 : Int) * 716981565562350331516 = (53954499739099917121 : Int) * 716981565562350331516 := rfl
  have hBridge38 : ((q11EdgeS004G008082P00AtanReduced - ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P00AtanReduced * ((q11EdgeS004G008082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P00AtanDown_exact : rdn q11EdgeS004G008082P00AtanRatio = q11EdgeS004G008082P00AtanDown := by
  have hBridge1 : q11EdgeS004G008082P00AtanRatio = N3.frac (53954499739099917121) (716981565562350331516) := rfl
  have hInt2 : 0 < (716981565562350331516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82740760269 : Int) * 716981565562350331516 ≤ (53954499739099917121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490782234659370215092 rfl
  have hInt4 : (53954499739099917121 : Int) * 1099511627776 < ((82740760269 : Int)+1) * 716981565562350331516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226199330902980116423 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P00AtanRatio) = N3.frac (82740760269) 1099511627776 := root129_rdn_cert (82740760269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82740760269 : Int) * 1099511627776 = (82740760269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P00AtanRatio) = q11EdgeS004G008082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P00AtanUp_exact : rup q11EdgeS004G008082P00AtanRatio = q11EdgeS004G008082P00AtanUp := by
  have hBridge1 : q11EdgeS004G008082P00AtanRatio = N3.frac (53954499739099917121) (716981565562350331516) := rfl
  have hInt2 : 0 < (716981565562350331516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82740760270 : Int)-1) * 716981565562350331516 < (53954499739099917121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490782234659370215091 rfl
  have hInt4 : (53954499739099917121 : Int) * 1099511627776 ≤ (82740760270 : Int) * 716981565562350331516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226199330902980116424 rfl
  have hBridge5 : (rup q11EdgeS004G008082P00AtanRatio) = N3.frac (82740760270) 1099511627776 := root129_rup_cert (82740760270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P00AtanUp = N3.frac (41370380135) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82740760270 : Int) * 549755813888 = (41370380135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P00AtanRatio) = q11EdgeS004G008082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P00AtanH0 : Rat := ((992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G008082P00AtanH1 : Rat := ((819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G008082P00AtanH2 : Rat := ((135499334655811594487944502487600229128878397345367348455176739461116141877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G008082P00AtanH3 : Rat := ((16006037345138572148868620540697355950220278173175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G008082P00AtanH4 : Rat := ((13236569715071891761196687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P00AtanP1 : Rat := ((6846033409892128952361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082P00AtanP2 : Rat := ((46868173449359250507795044924938735407474321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082P00AtanP3 : Rat := ((320861081294932653098015596323029830570772953776768531442739821881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082P00AtanP4 : Rat := ((2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082P00AtanP5 : Rat := ((15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082P00AtanP6 : Rat := ((102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082P00AtanH6_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 6 0 = q11EdgeS004G008082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P00AtanH5_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 5 1 = q11EdgeS004G008082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6846033409892128952361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH6)) = q11EdgeS004G008082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P00AtanDown ^ 2) 5 0 q11EdgeS004G008082P00AtanH6 q11EdgeS004G008082P00AtanH5 q11EdgeS004G008082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_baec16c423a135e3 : q11EdgeS004G008082P00AtanH4 = N3.frac (13236569715071891761196687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanH4_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 4 2 = q11EdgeS004G008082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH4 = N3.frac (13236569715071891761196687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baec16c423a135e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6846033409892128952361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6846033409892128952361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH5) = N3.frac (-6846033409892128952361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6846033409892128952361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236569715071891761196687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH5)) = N3.frac (13236569715071891761196687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236569715071891761196687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236569715071891761196687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH5)) = q11EdgeS004G008082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P00AtanDown ^ 2) 4 1 q11EdgeS004G008082P00AtanH5 q11EdgeS004G008082P00AtanH4 q11EdgeS004G008082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dad23c09256f781d : q11EdgeS004G008082P00AtanH3 = N3.frac (16006037345138572148868620540697355950220278173175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanH3_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 3 3 = q11EdgeS004G008082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH3 = N3.frac (16006037345138572148868620540697355950220278173175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dad23c09256f781d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P00AtanH4 = N3.frac (13236569715071891761196687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baec16c423a135e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6846033409892128952361 : Int) * (13236569715071891761196687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10068666500194278767416088454536752284997114223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH4) = N3.frac (-10068666500194278767416088454536752284997114223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10068666500194278767416088454536752284997114223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16006037345138572148868620540697355950220278173175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH4)) = N3.frac (16006037345138572148868620540697355950220278173175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16006037345138572148868620540697355950220278173175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16006037345138572148868620540697355950220278173175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH4)) = q11EdgeS004G008082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P00AtanDown ^ 2) 3 2 q11EdgeS004G008082P00AtanH4 q11EdgeS004G008082P00AtanH3 q11EdgeS004G008082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_797c3bf6f6391dd0 : q11EdgeS004G008082P00AtanH2 = N3.frac (135499334655811594487944502487600229128878397345367348455176739461116141877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanH2_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 2 4 = q11EdgeS004G008082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH2 = N3.frac (135499334655811594487944502487600229128878397345367348455176739461116141877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_797c3bf6f6391dd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P00AtanH3 = N3.frac (16006037345138572148868620540697355950220278173175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dad23c09256f781d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6846033409892128952361 : Int) * (16006037345138572148868620540697355950220278173175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-109577866424799777993881013920899317967572542811062264037387607683116175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH3) = N3.frac (-109577866424799777993881013920899317967572542811062264037387607683116175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-109577866424799777993881013920899317967572542811062264037387607683116175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135499334655811594487944502487600229128878397345367348455176739461116141877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH3)) = N3.frac (135499334655811594487944502487600229128878397345367348455176739461116141877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135499334655811594487944502487600229128878397345367348455176739461116141877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135499334655811594487944502487600229128878397345367348455176739461116141877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH3)) = q11EdgeS004G008082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P00AtanDown ^ 2) 2 3 q11EdgeS004G008082P00AtanH3 q11EdgeS004G008082P00AtanH2 q11EdgeS004G008082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a3c0130620534202 : q11EdgeS004G008082P00AtanH1 = N3.frac (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanH1_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 1 5 = q11EdgeS004G008082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH1 = N3.frac (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3c0130620534202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P00AtanH2 = N3.frac (135499334655811594487944502487600229128878397345367348455176739461116141877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_797c3bf6f6391dd0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6846033409892128952361 : Int) * (135499334655811594487944502487600229128878397345367348455176739461116141877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-927632972071840571346130050078721668100928625730491619176571753424503020061667360041474250121597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH2) = N3.frac (-927632972071840571346130050078721668100928625730491619176571753424503020061667360041474250121597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-927632972071840571346130050078721668100928625730491619176571753424503020061667360041474250121597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH2)) = N3.frac (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH2)) = q11EdgeS004G008082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P00AtanDown ^ 2) 1 4 q11EdgeS004G008082P00AtanH2 q11EdgeS004G008082P00AtanH1 q11EdgeS004G008082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac43a69c1a6fd807 : q11EdgeS004G008082P00AtanH0 = N3.frac (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanH0_exact : hsum (-q11EdgeS004G008082P00AtanDown ^ 2) 0 6 = q11EdgeS004G008082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge8 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (-6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P00AtanH0 = N3.frac (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac43a69c1a6fd807
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P00AtanH1 = N3.frac (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3c0130620534202
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6846033409892128952361 : Int) * (819572109913334860008044966725041399117738455230119841572081303751281085365361609678715980720216969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1870272682094158184673563874045561495821443625856237632077435000859909175247663988408380807331135579060771053268861604603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH1) = N3.frac (-1870272682094158184673563874045561495821443625856237632077435000859909175247663988408380807331135579060771053268861604603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1870272682094158184673563874045561495821443625856237632077435000859909175247663988408380807331135579060771053268861604603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH1)) = N3.frac (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P00AtanDown ^ 2)) * q11EdgeS004G008082P00AtanH1)) = q11EdgeS004G008082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P00AtanDown ^ 2) 0 5 q11EdgeS004G008082P00AtanH1 q11EdgeS004G008082P00AtanH0 q11EdgeS004G008082P00AtanH1_exact hBridge33
theorem q11EdgeS004G008082P00AtanP0_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba03874fa68ff8ae : q11EdgeS004G008082P00AtanP1 = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanP1_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP1 = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba03874fa68ff8ae
  have hBridge2 : q11EdgeS004G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge10 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6846033409892128952361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00AtanP0 * (q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6846033409892128952361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6846033409892128952361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P00AtanP0 * (q11EdgeS004G008082P00AtanDown ^ 2)) = q11EdgeS004G008082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00AtanDown ^ 2) 0 q11EdgeS004G008082P00AtanP0 q11EdgeS004G008082P00AtanP1 q11EdgeS004G008082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb5868c7d41f687a : q11EdgeS004G008082P00AtanP2 = N3.frac (46868173449359250507795044924938735407474321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanP2_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP2 = N3.frac (46868173449359250507795044924938735407474321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb5868c7d41f687a
  have hBridge2 : q11EdgeS004G008082P00AtanP1 = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba03874fa68ff8ae
  have hBridge3 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge10 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6846033409892128952361 : Int) * (6846033409892128952361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46868173449359250507795044924938735407474321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00AtanP1 * (q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (46868173449359250507795044924938735407474321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46868173449359250507795044924938735407474321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46868173449359250507795044924938735407474321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P00AtanP1 * (q11EdgeS004G008082P00AtanDown ^ 2)) = q11EdgeS004G008082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00AtanDown ^ 2) 1 q11EdgeS004G008082P00AtanP1 q11EdgeS004G008082P00AtanP2 q11EdgeS004G008082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff98c137e5ebfcb0 : q11EdgeS004G008082P00AtanP3 = N3.frac (320861081294932653098015596323029830570772953776768531442739821881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanP3_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP3 = N3.frac (320861081294932653098015596323029830570772953776768531442739821881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff98c137e5ebfcb0
  have hBridge2 : q11EdgeS004G008082P00AtanP2 = N3.frac (46868173449359250507795044924938735407474321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb5868c7d41f687a
  have hBridge3 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge10 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46868173449359250507795044924938735407474321 : Int) * (6846033409892128952361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (320861081294932653098015596323029830570772953776768531442739821881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00AtanP2 * (q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (320861081294932653098015596323029830570772953776768531442739821881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320861081294932653098015596323029830570772953776768531442739821881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (320861081294932653098015596323029830570772953776768531442739821881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P00AtanP2 * (q11EdgeS004G008082P00AtanDown ^ 2)) = q11EdgeS004G008082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00AtanDown ^ 2) 2 q11EdgeS004G008082P00AtanP2 q11EdgeS004G008082P00AtanP3 q11EdgeS004G008082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7118516676eba6d6 : q11EdgeS004G008082P00AtanP4 = N3.frac (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanP4_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP4 = N3.frac (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7118516676eba6d6
  have hBridge2 : q11EdgeS004G008082P00AtanP3 = N3.frac (320861081294932653098015596323029830570772953776768531442739821881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff98c137e5ebfcb0
  have hBridge3 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge10 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320861081294932653098015596323029830570772953776768531442739821881 : Int) * (6846033409892128952361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00AtanP3 * (q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P00AtanP3 * (q11EdgeS004G008082P00AtanDown ^ 2)) = q11EdgeS004G008082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00AtanDown ^ 2) 3 q11EdgeS004G008082P00AtanP3 q11EdgeS004G008082P00AtanP4 q11EdgeS004G008082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec34aa395f28d9a3 : q11EdgeS004G008082P00AtanP5 = N3.frac (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanP5_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP5 = N3.frac (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec34aa395f28d9a3
  have hBridge2 : q11EdgeS004G008082P00AtanP4 = N3.frac (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7118516676eba6d6
  have hBridge3 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge10 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2196625682479223385823088045096902671186824466993825100235725779308039187483192274411041 : Int) * (6846033409892128952361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00AtanP4 * (q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P00AtanP4 * (q11EdgeS004G008082P00AtanDown ^ 2)) = q11EdgeS004G008082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00AtanDown ^ 2) 4 q11EdgeS004G008082P00AtanP4 q11EdgeS004G008082P00AtanP5 q11EdgeS004G008082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_125ee5ec1de20103 : q11EdgeS004G008082P00AtanP6 = N3.frac (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanP6_exact : (q11EdgeS004G008082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P00AtanP6 = N3.frac (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_125ee5ec1de20103
  have hBridge2 : q11EdgeS004G008082P00AtanP5 = N3.frac (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec34aa395f28d9a3
  have hBridge3 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82740760269 : Int) * (82740760269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6846033409892128952361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P00AtanDown ^ 2) = (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanDown) := pow_two q11EdgeS004G008082P00AtanDown
  have hBridge10 : (q11EdgeS004G008082P00AtanDown ^ 2) = N3.frac (6846033409892128952361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15038172811279862616558413912625137166724505284430228605162155870234761033429710228423196472535019835621417801 : Int) * (6846033409892128952361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P00AtanP5 * (q11EdgeS004G008082P00AtanDown ^ 2)) = N3.frac (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P00AtanP5 * (q11EdgeS004G008082P00AtanDown ^ 2)) = q11EdgeS004G008082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P00AtanDown ^ 2) 5 q11EdgeS004G008082P00AtanP5 q11EdgeS004G008082P00AtanP6 q11EdgeS004G008082P00AtanP5_exact hBridge19
def q11EdgeS004G008082P00AtanSeries : QI := ⟨((1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139 : Rat) / (5005 * 2 ^ 520)), ((1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G008082P00AtanShifted : QI := ⟨((524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211 : Rat) / (477313995361328125 * 2 ^ 520)), ((524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G008082P00AtanPositive : QI := ⟨((2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G008082P00AtanValue : QI := ⟨((343791708273 : Rat) / 274877906944), ((687583416547 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8d0e119cba10eb75 : q11EdgeS004G008082P00AtanSeries.lo = N3.frac (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05586e84ad187e61 : q11EdgeS004G008082P00AtanSeries.hi = N3.frac (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanSeries_exact : atser q11EdgeS004G008082P00AtanRatio = q11EdgeS004G008082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P00AtanRatio q11EdgeS004G008082P00AtanDown q11EdgeS004G008082P00AtanUp q11EdgeS004G008082P00AtanH0 q11EdgeS004G008082P00AtanP6 q11EdgeS004G008082P00AtanSeries
    q11EdgeS004G008082P00AtanDown_exact q11EdgeS004G008082P00AtanUp_exact q11EdgeS004G008082P00AtanH0_exact q11EdgeS004G008082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P00AtanDown = N3.frac (82740760269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P00AtanUp = N3.frac (41370380135) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P00AtanH0 = N3.frac (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac43a69c1a6fd807
  have hBridge7 : q11EdgeS004G008082P00AtanP6 = N3.frac (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_125ee5ec1de20103
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82740760269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82740760269 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (82740760269 : Int) * (992295930381365648832855317347114010121115286613394814807726417267289425301236195944005080205521929523761950156238923345157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (82103319691588888894910921463379477370442439584590125256253742820051056434288367197948434489003207220747900856901291851188302879167233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanH0) = N3.frac (82103319691588888894910921463379477370442439584590125256253742820051056434288367197948434489003207220747900856901291851188302879167233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82740760269 : Int) * (102951833489753380877439836245568361991833636888070249249752337120415691141027885700853057526360688991135452497430603501219606378161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) = N3.frac (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) / (13 : Rat)) = N3.frac (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((82103319691588888894910921463379477370442439584590125256253742820051056434288367197948434489003207220747900856901291851188302879167233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanH0) - ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) / (13 : Rat))) = N3.frac (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((82103319691588888894910921463379477370442439584590125256253742820051056434288367197948434489003207220747900856901291851188302879167233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8518312974029690155112498361265188853217318285486215679204835233302784486325735361018215881584275915841205941196742902758403500457962658085309 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290338699666071546586859376441395509423261677671683297162642940431768006641986022600853787189041542318034848958600956324903385096617543975761106924129807947069 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanH0) + ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) / (13 : Rat))) = N3.frac (1290338699666071546586859376441395509423261677671683297162642940431768006641986022600853787189041542318034848958600956324903385096617543975761106924129807947069) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41370380135 : Int) * 1099511627776 - (82740760269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G008082P00AtanUp - q11EdgeS004G008082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1290338699666071546586859376441395509423261677671683297162642940431768006641986022600853787189041542318034848958600956324903385096617543975761106924129807947069 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanH0) + ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P00AtanUp - q11EdgeS004G008082P00AtanDown)) = N3.frac (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082P00AtanSeries.lo = N3.frac (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d0e119cba10eb75
  have hBridge52 : q11EdgeS004G008082P00AtanSeries.hi = N3.frac (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05586e84ad187e61
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanH0) - ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) / (13 : Rat))) = q11EdgeS004G008082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanH0) + ((q11EdgeS004G008082P00AtanDown * q11EdgeS004G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P00AtanUp - q11EdgeS004G008082P00AtanDown)) = q11EdgeS004G008082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c5fe8a1c660f514 : q11EdgeS004G008082P00AtanShifted.lo = N3.frac (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a338d1f740732ff : q11EdgeS004G008082P00AtanShifted.hi = N3.frac (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanShifted_exact : atanS q11EdgeS004G008082P00AtanReduced = q11EdgeS004G008082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P00AtanReduced q11EdgeS004G008082P00AtanRatio q11EdgeS004G008082P00AtanIndex q11EdgeS004G008082P00AtanSeries q11EdgeS004G008082P00AtanShifted
    q11EdgeS004G008082P00AtanIndex_exact q11EdgeS004G008082P00AtanRatio_exact q11EdgeS004G008082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P00AtanSeries.lo = N3.frac (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d0e119cba10eb75
  have hBridge9 : q11EdgeS004G008082P00AtanSeries.hi = N3.frac (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05586e84ad187e61
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1290338699666064987485869373579976072799523503476266319827563116045695018918856379456799316372813558291806029066145758596328663604582420005065754292883082259139 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082P00AtanSeries.lo) = N3.frac (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1290338699681695898081190917559460403558376475031955030866681121041818087224911008153646714117743674363867626274255890115166025244209261094035944792087790277949 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082P00AtanSeries.hi) = N3.frac (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P00AtanShifted.lo = N3.frac (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c5fe8a1c660f514
  have hBridge21 : q11EdgeS004G008082P00AtanShifted.hi = N3.frac (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a338d1f740732ff
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082P00AtanSeries.lo) = q11EdgeS004G008082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082P00AtanSeries.hi) = q11EdgeS004G008082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_05e2ad35bb05dc7f : q11EdgeS004G008082P00AtanPositive.lo = N3.frac (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28946c83737cf868 : q11EdgeS004G008082P00AtanPositive.hi = N3.frac (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P00AtanPositive_exact : atanP q11EdgeS004G008082P00AtanMagnitude = q11EdgeS004G008082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P00AtanMagnitude q11EdgeS004G008082P00AtanReduced q11EdgeS004G008082P00AtanShifted q11EdgeS004G008082P00AtanPositive
    q11EdgeS004G008082P00AtanReduced_exact q11EdgeS004G008082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P00AtanMagnitude = N3.frac (165527750735900082879) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (165527750735900082879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110657188117150082878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P00AtanShifted.lo = N3.frac (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c5fe8a1c660f514
  have hBridge24 : q11EdgeS004G008082P00AtanShifted.hi = N3.frac (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a338d1f740732ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (524412670669869304474295811436242398729481505807534384093976838484127304552525456623713968054832299378929111739796289321101612190957032918259694376773149026041646944772017837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P00AtanShifted.hi) = N3.frac (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (524412670668378624673339099069333559276515065124637666632242874644277802763425389646206277493744177524820777369219362940324374329501000853493193326859428912183239636994896211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P00AtanShifted.lo) = N3.frac (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P00AtanPositive.lo = N3.frac (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05e2ad35bb05dc7f
  have hBridge46 : q11EdgeS004G008082P00AtanPositive.hi = N3.frac (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28946c83737cf868
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P00AtanShifted.hi) = q11EdgeS004G008082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P00AtanShifted.lo) = q11EdgeS004G008082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P00AtanValue_exact : atanI q11EdgeS004G008082P00AtanArgument = q11EdgeS004G008082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P00AtanArgument q11EdgeS004G008082P00AtanMagnitude q11EdgeS004G008082P00AtanPositive q11EdgeS004G008082P00AtanValue
    q11EdgeS004G008082P00AtanMagnitude_exact q11EdgeS004G008082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P00AtanArgument = N3.frac (165527750735900082879) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (165527750735900082879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165527750735900082879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P00AtanPositive.lo = N3.frac (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05e2ad35bb05dc7f
  have hBridge10 : q11EdgeS004G008082P00AtanPositive.hi = N3.frac (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28946c83737cf868
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1375166833092 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80073531298444157673368942312449578610659729660020813551800975152061677638465167165365863743571682671821838785110664509247020112958350760111455211388702230328577462766665728 rfl
  have hInt13 : (2049073215825741465522700702771024096484899917962679677893554531146163490356885838110575581689599628564034980037742943391146078415679866571418502509739622545456677469910872403 : Int) * 1099511627776 < ((1375166833092 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1558258467953574848268232500949763797073769614384533113584586354580053287462074447553710817465543347982196946620733151030866216788257288463079472847093985769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P00AtanPositive.lo) = N3.frac (1375166833092) 1099511627776 := root129_rdn_cert (1375166833092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1375166833094 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80761315495969065060614481771114882466284926310874090273499831883698265496929617331119524502470022438917274548705709156101600233871486926667541874430536579257458715938258943 rfl
  have hInt17 : (2049073215827232145331849075134193030967574365861887462233710641706235761781667841736743847076190448491738697814365444925193410204165117713885569744159420855431039417980407469 : Int) * 1099511627776 ≤ (1375166833094 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1557570683756049940880986961491098493218144417733679836862887497848416699603609997387957156706645008215101510857138106384011636667344152296523386184052151420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G008082P00AtanPositive.hi) = N3.frac (1375166833094) 1099511627776 := root129_rup_cert (1375166833094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P00AtanValue.lo = N3.frac (343791708273) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G008082P00AtanValue.hi = N3.frac (687583416547) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375166833092 : Int) * 274877906944 = (343791708273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P00AtanPositive.lo) = q11EdgeS004G008082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1375166833094 : Int) * 549755813888 = (687583416547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P00AtanPositive.hi) = q11EdgeS004G008082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P00 : EV := ⟨⟨((271809487029 : Rat) / 1099511627776), ((271809487033 : Rat) / 1099511627776)⟩, ⟨((392007093789 : Rat) / 549755813888), ((784014187579 : Rat) / 1099511627776)⟩, ⟨((343791708273 : Rat) / 274877906944), ((687583416547 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G008082P00AtU_exact : edge q11EdgeS004G008082P00U q11EdgeS004G008082Y = q11EdgeS004G008082P00 := by
  refine q11Edge082_exact q11EdgeS004G008082P00U q11EdgeS004G008082Y q11EdgeS004G008082P00LogArgument q11EdgeS004G008082P00AtanArgument q11EdgeS004G008082P00LogValue q11EdgeS004G008082P00AtanValue q11EdgeS004G008082P00
    q11EdgeS004G008082P00LogArgument_exact q11EdgeS004G008082P00AtanArgument_exact q11EdgeS004G008082P00LogValue_exact q11EdgeS004G008082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P00U = N3.frac (165527750735900082879) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (165527750735900082879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165527750735900082879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P00LogValue.lo = N3.frac (392007093789) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G008082P00LogValue.hi = N3.frac (784014187579) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (392007093789 : Int) * (549755813888 : Int) = (392007093789 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) = N3.frac (392007093789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (784014187579 : Int) * (1099511627776 : Int) = (784014187579 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) = N3.frac (784014187579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P00AtanValue.lo = N3.frac (343791708273) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G008082P00AtanValue.hi = N3.frac (687583416547) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((392007093789 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-157748720099 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) - (1 : Rat)) = N3.frac (-157748720099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (165527750735900082879 : Int) * (-157748720099 : Int) * (46989731540907693644699402240000 : Int) = (-26111790819454543444910273085021 : Int) * 85473823748375605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) - (1 : Rat))) = N3.frac (-26111790819454543444910273085021) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (293685822130673085279371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (343791708273 : Int) * (293685822130673085279371264 : Int) = (235800555707508486498984375 : Int) * 17094764749675121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.lo) = N3.frac (235800555707508486498984375) (293685822130673085279371264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (293685822130673085279371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26111790819454543444910273085021 : Int) * 293685822130673085279371264 + (235800555707508486498984375 : Int) * 46989731540907693644699402240000) * (46989731540907693644699402240000 : Int) = (11616298093746814394927226914979 : Int) * 46989731540907693644699402240000 * 293685822130673085279371264 := rfl
  have hBridge57 : ((q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.lo)) = N3.frac (11616298093746814394927226914979) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((784014187579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-315497440197 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) - (1 : Rat)) = N3.frac (-315497440197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (165527750735900082879 : Int) * (-315497440197 : Int) * (93979463081815387289398804480000 : Int) = (-52223581638743559139084646087163 : Int) * 85473823748375605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) - (1 : Rat))) = N3.frac (-52223581638743559139084646087163) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (687583416547 : Int) * (587371644261346170558742528 : Int) = (471601111415702855030703125 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.hi) = N3.frac (471601111415702855030703125) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52223581638743559139084646087163 : Int) * 587371644261346170558742528 + (471601111415702855030703125 : Int) * 93979463081815387289398804480000) * (93979463081815387289398804480000 : Int) = (23232596187768897665827853912837 : Int) * 93979463081815387289398804480000 * 587371644261346170558742528 := rfl
  have hBridge77 : ((q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.hi)) = N3.frac (23232596187768897665827853912837) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46989731540907693644699402240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (271809487029 : Int) * 46989731540907693644699402240000 ≤ (11616298093746814394927226914979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22263803575755874592945501896704 rfl
  have hInt80 : (11616298093746814394927226914979 : Int) * 1099511627776 < ((271809487029 : Int)+1) * 46989731540907693644699402240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24725927965151819051753900343295 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.lo))) = N3.frac (271809487029) 1099511627776 := root129_rdn_cert (271809487029 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93979463081815387289398804480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((271809487033 : Int)-1) * 93979463081815387289398804480000 < (23232596187768897665827853912837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65250547803648568921277188800511 rfl
  have hInt84 : (23232596187768897665827853912837 : Int) * 1099511627776 ≤ (271809487033 : Int) * 93979463081815387289398804480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28728915278166818368121615679488 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.hi))) = N3.frac (271809487033) 1099511627776 := root129_rup_cert (271809487033 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P00.g.lo = N3.frac (271809487029) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (271809487029 : Int) * 1099511627776 = (271809487029 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.lo))) = q11EdgeS004G008082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P00.g.hi = N3.frac (271809487033) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (271809487033 : Int) * 1099511627776 = (271809487033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P00AtanValue.hi))) = q11EdgeS004G008082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P00.l.lo = N3.frac (392007093789) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (392007093789 : Int) * 549755813888 = (392007093789 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.lo) = q11EdgeS004G008082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P00.l.hi = N3.frac (784014187579) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (784014187579 : Int) * 1099511627776 = (784014187579 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P00LogValue.hi) = q11EdgeS004G008082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P00.a.lo = N3.frac (343791708273) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (343791708273 : Int) * 274877906944 = (343791708273 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G008082P00AtanValue.lo = q11EdgeS004G008082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P00.a.hi = N3.frac (687583416547) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (687583416547 : Int) * 549755813888 = (687583416547 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G008082P00AtanValue.hi = q11EdgeS004G008082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P00_exact : edge (q11EdgeS004G008082X - pinnedEdge 0) q11EdgeS004G008082Y = q11EdgeS004G008082P00 := by
  rw [q11EdgeS004G008082P00U_exact]
  exact q11EdgeS004G008082P00AtU_exact

end Li2Lean.P0.Q11Data
end
