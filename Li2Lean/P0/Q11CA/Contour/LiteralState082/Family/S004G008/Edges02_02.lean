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
def q11EdgeS004G008082P02U : Rat := ((144159294798806181629 : Rat) / 85473823748375605000)
def q11EdgeS004G008082P02LogArgument : Rat := ((23792680918987271868887698160702937093641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082P02AtanArgument : Rat := ((144159294798806181629 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082P02U_exact : q11EdgeS004G008082X - pinnedEdge 2 = q11EdgeS004G008082P02U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (16 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (144159294798806181629 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 2) = N3.frac (144159294798806181629) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P02U = N3.frac (144159294798806181629) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144159294798806181629 : Int) * 85473823748375605000 = (144159294798806181629 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 2) = q11EdgeS004G008082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P02LogArgument_exact : q11EdgeS004G008082P02U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P02LogArgument := by
  have hBridge1 : q11EdgeS004G008082P02U = N3.frac (144159294798806181629) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144159294798806181629 : Int) * (144159294798806181629 : Int) * (7305774546168377558641876159116025000000 : Int) = (20781902276889107011036135660702937093641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082P02U * q11EdgeS004G008082P02U) = N3.frac (20781902276889107011036135660702937093641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02U ^ 2) = (q11EdgeS004G008082P02U * q11EdgeS004G008082P02U) := pow_two q11EdgeS004G008082P02U
  have hBridge8 : (q11EdgeS004G008082P02U ^ 2) = N3.frac (20781902276889107011036135660702937093641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((20781902276889107011036135660702937093641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (23792680918987271868887698160702937093641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P02U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (23792680918987271868887698160702937093641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P02LogArgument = N3.frac (23792680918987271868887698160702937093641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23792680918987271868887698160702937093641 : Int) * 7305774546168377558641876159116025000000 = (23792680918987271868887698160702937093641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P02U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P02AtanArgument_exact : q11EdgeS004G008082P02U / q11EdgeS004G008082Y = q11EdgeS004G008082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P02U = N3.frac (144159294798806181629) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144159294798806181629 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (144159294798806181629 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P02U / q11EdgeS004G008082Y) = N3.frac (144159294798806181629) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P02AtanArgument = N3.frac (144159294798806181629) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144159294798806181629 : Int) * 54870562618750000000 = (144159294798806181629 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P02U / q11EdgeS004G008082Y) = q11EdgeS004G008082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P02LogK : Int := 2
def q11EdgeS004G008082P02LogDown : Rat := ((895193560965 : Rat) / 1099511627776)
def q11EdgeS004G008082P02LogUp : Rat := ((447596780483 : Rat) / 549755813888)
def q11EdgeS004G008082P02LogY : Rat := ((-204318066811 : Rat) / 1994705188741)
theorem q11EdgeS004G008082P02LogK_exact : logRed q11EdgeS004G008082P02LogArgument = q11EdgeS004G008082P02LogK := by
  have hBridge1 : q11EdgeS004G008082P02LogArgument = N3.frac (23792680918987271868887698160702937093641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-189354127278050841876639455905700428039 : Int) * 23792680918987271868887698160702937093641 + (616668677981968262942073836402274887853 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P02LogArgument.num = (23792680918987271868887698160702937093641 : Int) ∧ q11EdgeS004G008082P02LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-189354127278050841876639455905700428039) (616668677981968262942073836402274887853) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23792680918987271868887698160702937093641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23792680918987271868887698160702937093641 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23792680918987271868887698160702937093641 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (23792680918987271868887698160702937093641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (23792680918987271868887698160702937093641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P02LogArgument / pow2z (2 : Int)) = N3.frac (23792680918987271868887698160702937093641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (23792680918987271868887698160702937093641 : Int) * 3 ≤ (4 : Int) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45514349981732225331606924063747588719077 rfl
  have hBridge42 : (q11EdgeS004G008082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29223098184673510234567504636464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29223098184673510234567504636464099999999 rfl
  have hInt45 : (2 : Int) * 29223098184673510234567504636464100000000 ≤ (23792680918987271868887698160702937093641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12931846387614795137528085209180611280923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23792680918987271868887698160702937093641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G008082P02LogDown_exact : rdn (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK) = q11EdgeS004G008082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogArgument = N3.frac (23792680918987271868887698160702937093641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23792680918987271868887698160702937093641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (23792680918987271868887698160702937093641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK) = N3.frac (23792680918987271868887698160702937093641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29223098184673510234567504636464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (895193560965 : Int) * 29223098184673510234567504636464100000000 ≤ (23792680918987271868887698160702937093641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22964065197309743025802134829489948572416 rfl
  have hInt18 : (23792680918987271868887698160702937093641 : Int) * 1099511627776 < ((895193560965 : Int)+1) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6259032987363767208765369806974151427583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK)) = N3.frac (895193560965) 1099511627776 := root129_rdn_cert (895193560965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P02LogDown = N3.frac (895193560965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895193560965 : Int) * 1099511627776 = (895193560965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK)) = q11EdgeS004G008082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P02LogUp_exact : rup (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK) = q11EdgeS004G008082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogArgument = N3.frac (23792680918987271868887698160702937093641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29223098184673510234567504636464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23792680918987271868887698160702937093641 : Int) * 1 * (29223098184673510234567504636464100000000 : Int) = (23792680918987271868887698160702937093641 : Int) * 7305774546168377558641876159116025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK) = N3.frac (23792680918987271868887698160702937093641) (29223098184673510234567504636464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29223098184673510234567504636464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((895193560966 : Int)-1) * 29223098184673510234567504636464100000000 < (23792680918987271868887698160702937093641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22964065197309743025802134829489948572415 rfl
  have hInt18 : (23792680918987271868887698160702937093641 : Int) * 1099511627776 ≤ (895193560966 : Int) * 29223098184673510234567504636464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6259032987363767208765369806974151427584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK)) = N3.frac (895193560966) 1099511627776 := root129_rup_cert (895193560966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P02LogUp = N3.frac (447596780483) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895193560966 : Int) * 549755813888 = (447596780483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P02LogArgument / pow2z q11EdgeS004G008082P02LogK)) = q11EdgeS004G008082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P02LogY_exact : logCoordinate q11EdgeS004G008082P02LogDown = q11EdgeS004G008082P02LogY := by
  have hBridge1 : q11EdgeS004G008082P02LogDown = N3.frac (895193560965) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((895193560965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-204318066811 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P02LogDown - (1 : Rat)) = N3.frac (-204318066811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((895193560965 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1994705188741 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P02LogDown + (1 : Rat)) = N3.frac (1994705188741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-204318066811 : Int) * 1099511627776 * (1994705188741 : Int) = (-204318066811 : Int) * 1099511627776 * (1994705188741 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P02LogDown - (1 : Rat)) / (q11EdgeS004G008082P02LogDown + (1 : Rat))) = N3.frac (-204318066811) (1994705188741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P02LogDown = ((q11EdgeS004G008082P02LogDown - (1 : Rat)) / (q11EdgeS004G008082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P02LogDown = N3.frac (-204318066811) (1994705188741) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt23 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-204318066811 : Int) * 1994705188741 = (-204318066811 : Int) * 1994705188741 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P02LogDown = q11EdgeS004G008082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P02LogH0 : Rat := ((3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548 : Rat) / 3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465)
def q11EdgeS004G008082P02LogH1 : Rat := ((291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523 : Rat) / 868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265)
def q11EdgeS004G008082P02LogH2 : Rat := ((43981972433528139196411300469484417002389446945447618587563434398332655207008 : Rat) / 218260699761454231207087486365210547519153238053586933095034893651994614618065)
def q11EdgeS004G008082P02LogH3 : Rat := ((1580192062469548134147843537947855264787172511318399 : Rat) / 10971047721669667101264738301694750449314554631436773)
def q11EdgeS004G008082P02LogH4 : Rat := ((44143049541721411102203380 : Rat) / 393906030209036574883343019)
def q11EdgeS004G008082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P02LogP1 : Rat := ((41745872425384259709721 : Rat) / 3978848789990268433165081)
def q11EdgeS004G008082P02LogP2 : Rat := ((1742717864556457894265308452211364867181897841 : Rat) / 15831237693607023234148251517597042495403397736561)
def q11EdgeS004G008082P02LogP3 : Rat := ((72751277647211976724643771254156193216909843404169468208688536612361 : Rat) / 62990100941256632382997831562831326845354469856735045626272696580662226441)
def q11EdgeS004G008082P02LogP4 : Rat := ((3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281 : Rat) / 250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721)
def q11EdgeS004G008082P02LogP5 : Rat := ((126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601 : Rat) / 997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401)
def q11EdgeS004G008082P02LogP6 : Rat := ((5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321 : Rat) / 3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481)
theorem q11EdgeS004G008082P02LogH6_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 6 0 = q11EdgeS004G008082P02LogH6 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P02LogH5_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 5 1 = q11EdgeS004G008082P02LogH5 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41745872425384259709721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3978848789990268433165081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH6)) = q11EdgeS004G008082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 5 0 q11EdgeS004G008082P02LogH6 q11EdgeS004G008082P02LogH5 q11EdgeS004G008082P02LogH6_exact hBridge32
theorem q11EdgeS004G008082P02LogH4_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 4 2 = q11EdgeS004G008082P02LogH4 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH4 = N3.frac (44143049541721411102203380) (393906030209036574883343019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43767336689892952764815891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41745872425384259709721 : Int) * (1 : Int) * (43767336689892952764815891 : Int) = (41745872425384259709721 : Int) * 3978848789990268433165081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH5) = N3.frac (41745872425384259709721) (43767336689892952764815891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43767336689892952764815891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (393906030209036574883343019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43767336689892952764815891 + (41745872425384259709721 : Int) * 9) * (393906030209036574883343019 : Int) = (44143049541721411102203380 : Int) * 9 * 43767336689892952764815891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH5)) = N3.frac (44143049541721411102203380) (393906030209036574883343019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393906030209036574883343019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393906030209036574883343019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44143049541721411102203380 : Int) * 393906030209036574883343019 = (44143049541721411102203380 : Int) * 393906030209036574883343019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH5)) = q11EdgeS004G008082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 4 1 q11EdgeS004G008082P02LogH5 q11EdgeS004G008082P02LogH4 q11EdgeS004G008082P02LogH5_exact hBridge32
theorem q11EdgeS004G008082P02LogH3_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 3 3 = q11EdgeS004G008082P02LogH3 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH3 = N3.frac (1580192062469548134147843537947855264787172511318399) (10971047721669667101264738301694750449314554631436773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P02LogH4 = N3.frac (44143049541721411102203380) (393906030209036574883343019) := rfl
  have hInt19 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (393906030209036574883343019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1567292531667095300180676900242107207044936375919539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41745872425384259709721 : Int) * (44143049541721411102203380 : Int) * (1567292531667095300180676900242107207044936375919539 : Int) = (1842790114636119138166662529392579677462305056980 : Int) * 3978848789990268433165081 * 393906030209036574883343019 := rfl
  have hBridge23 : ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH4) = N3.frac (1842790114636119138166662529392579677462305056980) (1567292531667095300180676900242107207044936375919539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1567292531667095300180676900242107207044936375919539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10971047721669667101264738301694750449314554631436773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1567292531667095300180676900242107207044936375919539 + (1842790114636119138166662529392579677462305056980 : Int) * 7) * (10971047721669667101264738301694750449314554631436773 : Int) = (1580192062469548134147843537947855264787172511318399 : Int) * 7 * 1567292531667095300180676900242107207044936375919539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH4)) = N3.frac (1580192062469548134147843537947855264787172511318399) (10971047721669667101264738301694750449314554631436773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10971047721669667101264738301694750449314554631436773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10971047721669667101264738301694750449314554631436773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1580192062469548134147843537947855264787172511318399 : Int) * 10971047721669667101264738301694750449314554631436773 = (1580192062469548134147843537947855264787172511318399 : Int) * 10971047721669667101264738301694750449314554631436773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH4)) = q11EdgeS004G008082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 3 2 q11EdgeS004G008082P02LogH4 q11EdgeS004G008082P02LogH3 q11EdgeS004G008082P02LogH4_exact hBridge32
theorem q11EdgeS004G008082P02LogH2_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 2 4 = q11EdgeS004G008082P02LogH2 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH2 = N3.frac (43981972433528139196411300469484417002389446945447618587563434398332655207008) (218260699761454231207087486365210547519153238053586933095034893651994614618065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P02LogH3 = N3.frac (1580192062469548134147843537947855264787172511318399) (10971047721669667101264738301694750449314554631436773) := rfl
  have hInt19 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10971047721669667101264738301694750449314554631436773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43652139952290846241417497273042109503830647610717386619006978730398922923613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41745872425384259709721 : Int) * (1580192062469548134147843537947855264787172511318399 : Int) * (43652139952290846241417497273042109503830647610717386619006978730398922923613 : Int) = (65966496247458590998760639288461499711759866946046393711291133586746456679 : Int) * 3978848789990268433165081 * 10971047721669667101264738301694750449314554631436773 := rfl
  have hBridge23 : ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH3) = N3.frac (65966496247458590998760639288461499711759866946046393711291133586746456679) (43652139952290846241417497273042109503830647610717386619006978730398922923613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43652139952290846241417497273042109503830647610717386619006978730398922923613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (218260699761454231207087486365210547519153238053586933095034893651994614618065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43652139952290846241417497273042109503830647610717386619006978730398922923613 + (65966496247458590998760639288461499711759866946046393711291133586746456679 : Int) * 5) * (218260699761454231207087486365210547519153238053586933095034893651994614618065 : Int) = (43981972433528139196411300469484417002389446945447618587563434398332655207008 : Int) * 5 * 43652139952290846241417497273042109503830647610717386619006978730398922923613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH3)) = N3.frac (43981972433528139196411300469484417002389446945447618587563434398332655207008) (218260699761454231207087486365210547519153238053586933095034893651994614618065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218260699761454231207087486365210547519153238053586933095034893651994614618065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (218260699761454231207087486365210547519153238053586933095034893651994614618065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43981972433528139196411300469484417002389446945447618587563434398332655207008 : Int) * 218260699761454231207087486365210547519153238053586933095034893651994614618065 = (43981972433528139196411300469484417002389446945447618587563434398332655207008 : Int) * 218260699761454231207087486365210547519153238053586933095034893651994614618065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH3)) = q11EdgeS004G008082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 2 3 q11EdgeS004G008082P02LogH3 q11EdgeS004G008082P02LogH2 q11EdgeS004G008082P02LogH3_exact hBridge32
theorem q11EdgeS004G008082P02LogH1_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 1 5 = q11EdgeS004G008082P02LogH1 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH1 = N3.frac (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523) (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P02LogH2 = N3.frac (43981972433528139196411300469484417002389446945447618587563434398332655207008) (218260699761454231207087486365210547519153238053586933095034893651994614618065) := rfl
  have hInt19 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (218260699761454231207087486365210547519153238053586933095034893651994614618065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41745872425384259709721 : Int) * (43981972433528139196411300469484417002389446945447618587563434398332655207008 : Int) * (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) = (1836065810226832991501292713962937366230578965446833305923133256028519506305845066330640073244924768 : Int) * 3978848789990268433165081 * 218260699761454231207087486365210547519153238053586933095034893651994614618065 := rfl
  have hBridge23 : ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH2) = N3.frac (1836065810226832991501292713962937366230578965446833305923133256028519506305845066330640073244924768) (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 + (1836065810226832991501292713962937366230578965446833305923133256028519506305845066330640073244924768 : Int) * 3) * (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) = (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523 : Int) * 3 * 868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH2)) = N3.frac (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523) (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523 : Int) * 868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 = (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523 : Int) * 868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH2)) = q11EdgeS004G008082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 1 4 q11EdgeS004G008082P02LogH2 q11EdgeS004G008082P02LogH1 q11EdgeS004G008082P02LogH2_exact hBridge32
theorem q11EdgeS004G008082P02LogH0_exact : hsum (q11EdgeS004G008082P02LogY ^ 2) 0 6 = q11EdgeS004G008082P02LogH0 := by
  have hBridge1 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt2 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge6 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge8 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P02LogH0 = N3.frac (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548) (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P02LogH1 = N3.frac (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523) (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265) := rfl
  have hInt19 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41745872425384259709721 : Int) * (291311506192990645622013127133047886794661558791600940899461282081496115681956989197837321412548187523 : Int) * (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) = (12161052973579124196163050656263106227265580054291519160012573386083972767289932541467357734218325532267100697499512654011083 : Int) * 3978848789990268433165081 * 868426321148291437891535503257254848285292939478462322780614446476402788526953432394520044017909788265 := rfl
  have hBridge23 : ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH1) = N3.frac (12161052973579124196163050656263106227265580054291519160012573386083972767289932541467357734218325532267100697499512654011083) (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 + (12161052973579124196163050656263106227265580054291519160012573386083972767289932541467357734218325532267100697499512654011083 : Int) * 1) * (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) = (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548 : Int) * 1 * 3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH1)) = N3.frac (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548) (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548 : Int) * 3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 = (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548 : Int) * 3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P02LogY ^ 2) * q11EdgeS004G008082P02LogH1)) = q11EdgeS004G008082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 0 5 q11EdgeS004G008082P02LogH1 q11EdgeS004G008082P02LogH0 q11EdgeS004G008082P02LogH1_exact hBridge32
theorem q11EdgeS004G008082P02LogP0_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P02LogP0 := by
  have hBridge1 : q11EdgeS004G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P02LogP1_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P02LogP1 := by
  have hBridge1 : q11EdgeS004G008082P02LogP1 = N3.frac (41745872425384259709721) (3978848789990268433165081) := rfl
  have hBridge2 : q11EdgeS004G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt4 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge8 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge10 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41745872425384259709721 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1 * 3978848789990268433165081 := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogP0 * (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41745872425384259709721 : Int) * 3978848789990268433165081 = (41745872425384259709721 : Int) * 3978848789990268433165081 := rfl
  have hBridge19 : (q11EdgeS004G008082P02LogP0 * (q11EdgeS004G008082P02LogY ^ 2)) = q11EdgeS004G008082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 0 q11EdgeS004G008082P02LogP0 q11EdgeS004G008082P02LogP1 q11EdgeS004G008082P02LogP0_exact hBridge19
theorem q11EdgeS004G008082P02LogP2_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P02LogP2 := by
  have hBridge1 : q11EdgeS004G008082P02LogP2 = N3.frac (1742717864556457894265308452211364867181897841) (15831237693607023234148251517597042495403397736561) := rfl
  have hBridge2 : q11EdgeS004G008082P02LogP1 = N3.frac (41745872425384259709721) (3978848789990268433165081) := rfl
  have hBridge3 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt4 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge8 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge10 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge9.trans hBridge8
  have hInt11 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15831237693607023234148251517597042495403397736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41745872425384259709721 : Int) * (41745872425384259709721 : Int) * (15831237693607023234148251517597042495403397736561 : Int) = (1742717864556457894265308452211364867181897841 : Int) * 3978848789990268433165081 * 3978848789990268433165081 := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogP1 * (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (1742717864556457894265308452211364867181897841) (15831237693607023234148251517597042495403397736561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15831237693607023234148251517597042495403397736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15831237693607023234148251517597042495403397736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1742717864556457894265308452211364867181897841 : Int) * 15831237693607023234148251517597042495403397736561 = (1742717864556457894265308452211364867181897841 : Int) * 15831237693607023234148251517597042495403397736561 := rfl
  have hBridge19 : (q11EdgeS004G008082P02LogP1 * (q11EdgeS004G008082P02LogY ^ 2)) = q11EdgeS004G008082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 1 q11EdgeS004G008082P02LogP1 q11EdgeS004G008082P02LogP2 q11EdgeS004G008082P02LogP1_exact hBridge19
theorem q11EdgeS004G008082P02LogP3_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P02LogP3 := by
  have hBridge1 : q11EdgeS004G008082P02LogP3 = N3.frac (72751277647211976724643771254156193216909843404169468208688536612361) (62990100941256632382997831562831326845354469856735045626272696580662226441) := rfl
  have hBridge2 : q11EdgeS004G008082P02LogP2 = N3.frac (1742717864556457894265308452211364867181897841) (15831237693607023234148251517597042495403397736561) := rfl
  have hBridge3 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt4 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge8 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge10 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge9.trans hBridge8
  have hInt11 : (15831237693607023234148251517597042495403397736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62990100941256632382997831562831326845354469856735045626272696580662226441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1742717864556457894265308452211364867181897841 : Int) * (41745872425384259709721 : Int) * (62990100941256632382997831562831326845354469856735045626272696580662226441 : Int) = (72751277647211976724643771254156193216909843404169468208688536612361 : Int) * 15831237693607023234148251517597042495403397736561 * 3978848789990268433165081 := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogP2 * (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (72751277647211976724643771254156193216909843404169468208688536612361) (62990100941256632382997831562831326845354469856735045626272696580662226441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62990100941256632382997831562831326845354469856735045626272696580662226441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62990100941256632382997831562831326845354469856735045626272696580662226441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72751277647211976724643771254156193216909843404169468208688536612361 : Int) * 62990100941256632382997831562831326845354469856735045626272696580662226441 = (72751277647211976724643771254156193216909843404169468208688536612361 : Int) * 62990100941256632382997831562831326845354469856735045626272696580662226441 := rfl
  have hBridge19 : (q11EdgeS004G008082P02LogP2 * (q11EdgeS004G008082P02LogY ^ 2)) = q11EdgeS004G008082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 2 q11EdgeS004G008082P02LogP2 q11EdgeS004G008082P02LogP3 q11EdgeS004G008082P02LogP2_exact hBridge19
theorem q11EdgeS004G008082P02LogP4_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P02LogP4 := by
  have hBridge1 : q11EdgeS004G008082P02LogP4 = N3.frac (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281) (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721) := rfl
  have hBridge2 : q11EdgeS004G008082P02LogP3 = N3.frac (72751277647211976724643771254156193216909843404169468208688536612361) (62990100941256632382997831562831326845354469856735045626272696580662226441) := rfl
  have hBridge3 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt4 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge8 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge10 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge9.trans hBridge8
  have hInt11 : (62990100941256632382997831562831326845354469856735045626272696580662226441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72751277647211976724643771254156193216909843404169468208688536612361 : Int) * (41745872425384259709721 : Int) * (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 : Int) = (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281 : Int) * 62990100941256632382997831562831326845354469856735045626272696580662226441 * 3978848789990268433165081 := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogP3 * (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281) (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281 : Int) * 250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 = (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281 : Int) * 250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 := rfl
  have hBridge19 : (q11EdgeS004G008082P02LogP3 * (q11EdgeS004G008082P02LogY ^ 2)) = q11EdgeS004G008082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 3 q11EdgeS004G008082P02LogP3 q11EdgeS004G008082P02LogP4 q11EdgeS004G008082P02LogP3_exact hBridge19
theorem q11EdgeS004G008082P02LogP5_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P02LogP5 := by
  have hBridge1 : q11EdgeS004G008082P02LogP5 = N3.frac (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601) (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401) := rfl
  have hBridge2 : q11EdgeS004G008082P02LogP4 = N3.frac (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281) (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721) := rfl
  have hBridge3 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt4 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge8 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge10 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge9.trans hBridge8
  have hInt11 : (250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3037065555444220722109597778368052916946021458397510498535118652314525578974191118560461281 : Int) * (41745872425384259709721 : Int) * (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 : Int) = (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601 : Int) * 250628086911483820459317605557649306864442406775891002245487574740664585433464194053252537956106721 * 3978848789990268433165081 := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogP4 * (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601) (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601 : Int) * 997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 = (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601 : Int) * 997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 := rfl
  have hBridge19 : (q11EdgeS004G008082P02LogP4 * (q11EdgeS004G008082P02LogY ^ 2)) = q11EdgeS004G008082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 4 q11EdgeS004G008082P02LogP4 q11EdgeS004G008082P02LogP5 q11EdgeS004G008082P02LogP4_exact hBridge19
theorem q11EdgeS004G008082P02LogP6_exact : (q11EdgeS004G008082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P02LogP6 := by
  have hBridge1 : q11EdgeS004G008082P02LogP6 = N3.frac (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321) (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481) := rfl
  have hBridge2 : q11EdgeS004G008082P02LogP5 = N3.frac (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601) (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401) := rfl
  have hBridge3 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hInt4 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge8 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge10 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge9.trans hBridge8
  have hInt11 : (997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126784951225103224397467289609701048815541506920540563736874877103756270483318517126761518425946895572224919812601 : Int) * (41745872425384259709721 : Int) * (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 : Int) = (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321 : Int) * 997211260345333232160646106445969060374406137275749139483653699396849599308221683305199725792495773939182676603770246609401 * 3978848789990268433165081 := rfl
  have hBridge15 : (q11EdgeS004G008082P02LogP5 * (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321) (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321 : Int) * 3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 = (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321 : Int) * 3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 := rfl
  have hBridge19 : (q11EdgeS004G008082P02LogP5 * (q11EdgeS004G008082P02LogY ^ 2)) = q11EdgeS004G008082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02LogY ^ 2) 5 q11EdgeS004G008082P02LogP5 q11EdgeS004G008082P02LogP6 q11EdgeS004G008082P02LogP5_exact hBridge19
def q11EdgeS004G008082P02LogPositive : QI := ⟨((649103803185 : Rat) / 549755813888), ((324551901593 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082P02LogPositive_exact : logPos q11EdgeS004G008082P02LogArgument q11EdgeS004G008082P02LogK = q11EdgeS004G008082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P02LogArgument q11EdgeS004G008082P02LogK q11EdgeS004G008082P02LogDown q11EdgeS004G008082P02LogUp q11EdgeS004G008082P02LogY q11EdgeS004G008082P02LogH0 q11EdgeS004G008082P02LogP6 q11EdgeS004G008082P02LogPositive
    q11EdgeS004G008082P02LogDown_exact q11EdgeS004G008082P02LogUp_exact q11EdgeS004G008082P02LogY_exact q11EdgeS004G008082P02LogH0_exact q11EdgeS004G008082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P02LogDown = N3.frac (895193560965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P02LogUp = N3.frac (447596780483) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P02LogY = N3.frac (-204318066811) (1994705188741) := rfl
  have hBridge7 : q11EdgeS004G008082P02LogH0 = N3.frac (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548) (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465) := rfl
  have hBridge8 : q11EdgeS004G008082P02LogP6 = N3.frac (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321) (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (895193560965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895193560964 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1994705188741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1994705188740 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-204318066811 : Int) * 1 < (0 : Int) * 1994705188741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204318066810 rfl
  have hBridge16 : q11EdgeS004G008082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082P02LogY) = N3.frac (204318066811) (1994705188741) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-204318066811) (1994705188741))
  have hInt18 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-204318066811 : Int) * (3467498070070158773632801809491545900424582845714762287470872641796167834370278065193984407605216182231535075129563417155585548 : Int) * (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) = (-708472502347608259768484625292815369222623071137553306100456944642981490626635655836952319868374816433281134551412042747656391578090047428 : Int) * 1994705188741 * 3455337017096579649436638758835282794197317265660470768310860068410083861602988132652517049870997856699267974432063904501574465 := rfl
  have hBridge22 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0) = N3.frac (-708472502347608259768484625292815369222623071137553306100456944642981490626635655836952319868374816433281134551412042747656391578090047428) (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-708472502347608259768484625292815369222623071137553306100456944642981490626635655836952319868374816433281134551412042747656391578090047428 : Int) * (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) = (-1416945004695216519536969250585630738445246142275106612200913889285962981253271311673904639736749632866562269102824085495312783156180094856 : Int) * 1 * 6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) = N3.frac (-1416945004695216519536969250585630738445246142275106612200913889285962981253271311673904639736749632866562269102824085495312783156180094856) (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7914497130893191265926142445895482077638308800300574974027082321461298481939365454474894872127781778686107964085347621416317327498314797480943773848871292550421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204318066811 : Int) * (5292748399301725011707566273492339932075309469600590216119873717394899995189994840308617435372779460414046422829840501304737561977994321 : Int) * (7914497130893191265926142445895482077638308800300574974027082321461298481939365454474894872127781778686107964085347621416317327498314797480943773848871292550421 : Int) = (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * 1994705188741 * 3967752816589699684900591424833725269198286346375434800023633935945719180334125416556197345419266812339804901606117539874862064303731087419159526481 := rfl
  have hBridge32 : ((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) = N3.frac (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331) (7914497130893191265926142445895482077638308800300574974027082321461298481939365454474894872127781778686107964085347621416317327498314797480943773848871292550421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1994705188741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-204318066811 : Int) * (-204318066811 : Int) * (3978848789990268433165081 : Int) = (41745872425384259709721 : Int) * 1994705188741 * 1994705188741 := rfl
  have hBridge37 : (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) = N3.frac (41745872425384259709721) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082P02LogY ^ 2) = (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogY) := pow_two q11EdgeS004G008082P02LogY
  have hBridge39 : (q11EdgeS004G008082P02LogY ^ 2) = N3.frac (41745872425384259709721) (3978848789990268433165081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3978848789990268433165081 - (41745872425384259709721 : Int) * 1) * (3978848789990268433165081 : Int) = (3937102917564884173455360 : Int) * 1 * 3978848789990268433165081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2)) = N3.frac (3937102917564884173455360) (3978848789990268433165081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7914497130893191265926142445895482077638308800300574974027082321461298481939365454474894872127781778686107964085347621416317327498314797480943773848871292550421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3978848789990268433165081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7831458642884164663572019770280407056475668859231987718676885821497546820300768435896752797559241885848008899185759263930739459238099180502470636967563110645760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3937102917564884173455360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * 3978848789990268433165081 * (7831458642884164663572019770280407056475668859231987718676885821497546820300768435896752797559241885848008899185759263930739459238099180502470636967563110645760 : Int) = (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * 7914497130893191265926142445895482077638308800300574974027082321461298481939365454474894872127781778686107964085347621416317327498314797480943773848871292550421 * (3937102917564884173455360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))) = N3.frac (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331) (7831458642884164663572019770280407056475668859231987718676885821497546820300768435896752797559241885848008899185759263930739459238099180502470636967563110645760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7831458642884164663572019770280407056475668859231987718676885821497546820300768435896752797559241885848008899185759263930739459238099180502470636967563110645760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * (3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 : Int) = (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * 1 * 7831458642884164663572019770280407056475668859231987718676885821497546820300768435896752797559241885848008899185759263930739459238099180502470636967563110645760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2)))) = N3.frac (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331) (3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G008082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((447596780483 : Int) * 1099511627776 - (895193560965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082P02LogUp - q11EdgeS004G008082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (895193560965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (895193560965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (895193560965 : Int) = (1 : Int) * 1099511627776 * (895193560965 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082P02LogUp - q11EdgeS004G008082P02LogDown) / q11EdgeS004G008082P02LogDown) = N3.frac (1) (895193560965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1416945004695216519536969250585630738445246142275106612200913889285962981253271311673904639736749632866562269102824085495312783156180094856 : Int) * 3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 - (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * 6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565) * (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 : Int) = (-16905025187945513919343968914934675126785174997079351379503194029670256175312443737472060544167444149560705242468688799906817020899552825307364246708881782373703 : Int) * 6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 * 3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) = N3.frac (-16905025187945513919343968914934675126785174997079351379503194029670256175312443737472060544167444149560705242468688799906817020899552825307364246708881782373703) (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16905025187945513919343968914934675126785174997079351379503194029670256175312443737472060544167444149560705242468688799906817020899552825307364246708881782373703 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480) * (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 : Int) = (9259261879900068964059731690761884187319433915236573542080982194731792382501487187938175939558640007573469242064323405775235778688005641756502834129770461359987953027354897257 : Int) * 82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogK : Rat) * L2.lo)) = N3.frac (9259261879900068964059731690761884187319433915236573542080982194731792382501487187938175939558640007573469242064323405775235778688005641756502834129770461359987953027354897257) (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7475483250025793542500564326176752190272229365630533731464300102338567419378006234265082215852003618309463040131861115570251302000003763206903789832673878343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1416945004695216519536969250585630738445246142275106612200913889285962981253271311673904639736749632866562269102824085495312783156180094856 : Int) * 3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 + (1081404121062343156689616283061618208538486282093354365262213287375574110087892944420921373019535028483645666742602907230055101859041096989856580331 : Int) * 6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565) * (7475483250025793542500564326176752190272229365630533731464300102338567419378006234265082215852003618309463040131861115570251302000003763206903789832673878343680 : Int) = (-1536820471627281358750850045668519203899689730210975905059570286029931201567515420440760821863796859263080433752034152900329790799626410093571320057755255090891 : Int) * 6892378676851396853455050129763168747329469595995127381926427414517976500946426565952222166931649289449319796216046792910986492739491098565 * 3915729321442082331786009885140203528237834429615993859338442910748773410150384217948376398779620942924004449592879631965369729619049590251235318483781555322880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) = N3.frac (-1536820471627281358750850045668519203899689730210975905059570286029931201567515420440760821863796859263080433752034152900329790799626410093571320057755255090891) (7475483250025793542500564326176752190272229365630533731464300102338567419378006234265082215852003618309463040131861115570251302000003763206903789832673878343680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7475483250025793542500564326176752190272229365630533731464300102338567419378006234265082215852003618309463040131861115570251302000003763206903789832673878343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (895193560965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1536820471627281358750850045668519203899689730210975905059570286029931201567515420440760821863796859263080433752034152900329790799626410093571320057755255090891 : Int) * 895193560965 + (1 : Int) * 7475483250025793542500564326176752190272229365630533731464300102338567419378006234265082215852003618309463040131861115570251302000003763206903789832673878343680) * (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 : Int) = (-16905025187808237364462581139386417585953270890566213792401124011804802060282560880157831800767212995964098011156317798366736956800189382106788192595294889542329 : Int) * 7475483250025793542500564326176752190272229365630533731464300102338567419378006234265082215852003618309463040131861115570251302000003763206903789832673878343680 * 895193560965 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogUp - q11EdgeS004G008082P02LogDown) / q11EdgeS004G008082P02LogDown)) = N3.frac (-16905025187808237364462581139386417585953270890566213792401124011804802060282560880157831800767212995964098011156317798366736956800189382106788192595294889542329) (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16905025187808237364462581139386417585953270890566213792401124011804802060282560880157831800767212995964098011156317798366736956800189382106788192595294889542329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480) * (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 : Int) = (9259261879913160676538927133633819554786066426536567642202295200552002444254006553207424637471480592399980533574058044098341423961430208763865350795952690938189808055156298903 : Int) * 82230315750283728967506207587944274092994523021935871046107301125724241613158068576915904374372039801404093441450472271272764322000041395275941688159412661780480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogUp - q11EdgeS004G008082P02LogDown) / q11EdgeS004G008082P02LogDown)) + ((q11EdgeS004G008082P02LogK : Rat) * L2.hi)) = N3.frac (9259261879913160676538927133633819554786066426536567642202295200552002444254006553207424637471480592399980533574058044098341423961430208763865350795952690938189808055156298903) (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1298207606370 : Int) * 7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 ≤ (9259261879900068964059731690761884187319433915236573542080982194731792382501487187938175939558640007573469242064323405775235778688005641756502834129770461359987953027354897257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662716322415651030167149645799428307964597697232752132534340383568629232639725963451634750153714325517061505342967812183773191456214916913753938199291188857210138689307410432 rfl
  have hInt115 : (9259261879900068964059731690761884187319433915236573542080982194731792382501487187938175939558640007573469242064323405775235778688005641756502834129770461359987953027354897257 : Int) * 1099511627776 < ((1298207606370 : Int)+1) * 7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7179377693686541750089713718224187919470945651264244846807862864047589488097547117080048635158560588404685076826610002993454240985500456628644675554925259142789861310692589567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogK : Rat) * L2.lo))) = N3.frac (1298207606370) 1099511627776 := root129_rdn_cert (1298207606370 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1298207606372 : Int)-1) * 7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 < (9259261879913160676538927133633819554786066426536567642202295200552002444254006553207424637471480592399980533574058044098341423961430208763865350795952690938189808055156298903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7215112404689012176873158472477637945188281232316937252970664131718457088056409241635796559434676098707695655621909063204432023227645219533307379418730249577898996937133129727 rfl
  have hInt119 : (9259261879913160676538927133633819554786066426536567642202295200552002444254006553207424637471480592399980533574058044098341423961430208763865350795952690938189808055156298903 : Int) * 1099511627776 ≤ (1298207606372 : Int) * 7842094016102192780256863364023616227435543348496996979342203247616218720737273080531683385312274913921746582169577815177227432441715373542398613754216448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626981611413180603383704891545978282247262116180059726371539115897761632680863838895886825877598815214050926547668751972795409214070154009091234335486198422101003062866870272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogUp - q11EdgeS004G008082P02LogDown) / q11EdgeS004G008082P02LogDown)) + ((q11EdgeS004G008082P02LogK : Rat) * L2.hi))) = N3.frac (1298207606372) 1099511627776 := root129_rup_cert (1298207606372 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082P02LogPositive.lo = N3.frac (649103803185) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G008082P02LogPositive.hi = N3.frac (324551901593) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1298207606370 : Int) * 549755813888 = (649103803185 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogK : Rat) * L2.lo))) = q11EdgeS004G008082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1298207606372 : Int) * 274877906944 = (324551901593 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082P02LogY * q11EdgeS004G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P02LogY) * q11EdgeS004G008082P02LogP6) / ((1 : Rat) - (q11EdgeS004G008082P02LogY ^ 2))))) + ((q11EdgeS004G008082P02LogUp - q11EdgeS004G008082P02LogDown) / q11EdgeS004G008082P02LogDown)) + ((q11EdgeS004G008082P02LogK : Rat) * L2.hi))) = q11EdgeS004G008082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082P02LogValue : QI := ⟨((649103803185 : Rat) / 549755813888), ((324551901593 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082P02LogValue_exact : logI q11EdgeS004G008082P02LogArgument = q11EdgeS004G008082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P02LogArgument q11EdgeS004G008082P02LogK q11EdgeS004G008082P02LogPositive q11EdgeS004G008082P02LogValue q11EdgeS004G008082P02LogK_exact q11EdgeS004G008082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P02LogArgument = N3.frac (23792680918987271868887698160702937093641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (23792680918987271868887698160702937093641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23792680918987271868887698160702937093640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P02LogPositive.lo = N3.frac (649103803185) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G008082P02LogPositive.hi = N3.frac (324551901593) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G008082P02LogValue.lo = N3.frac (649103803185) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G008082P02LogValue.hi = N3.frac (324551901593) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (649103803185 : Int) * 549755813888 = (649103803185 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G008082P02LogPositive.lo = q11EdgeS004G008082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324551901593 : Int) * 274877906944 = (324551901593 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G008082P02LogPositive.hi = q11EdgeS004G008082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P02AtanMagnitude : Rat := ((144159294798806181629 : Rat) / 54870562618750000000)
def q11EdgeS004G008082P02AtanReduced : Rat := ((54870562618750000000 : Rat) / 144159294798806181629)
def q11EdgeS004G008082P02AtanRatio : Rat := ((-34418169561306181629 : Rat) / 343189152216362363258)
def q11EdgeS004G008082P02AtanDown : Rat := ((-55134577237 : Rat) / 549755813888)
def q11EdgeS004G008082P02AtanUp : Rat := ((-110269154473 : Rat) / 1099511627776)
def q11EdgeS004G008082P02AtanIndex : Nat := 2
theorem q11EdgeS004G008082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P02AtanArgument = q11EdgeS004G008082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P02AtanArgument = N3.frac (144159294798806181629) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (144159294798806181629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144159294798806181629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P02AtanMagnitude = N3.frac (144159294798806181629) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (144159294798806181629 : Int) * 54870562618750000000 = (144159294798806181629 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082P02AtanArgument = q11EdgeS004G008082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P02AtanMagnitude = q11EdgeS004G008082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P02AtanMagnitude = N3.frac (144159294798806181629) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (144159294798806181629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89288732180056181628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (144159294798806181629 : Int) = (54870562618750000000 : Int) * 1 * (144159294798806181629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P02AtanMagnitude) = N3.frac (54870562618750000000) (144159294798806181629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P02AtanReduced = N3.frac (54870562618750000000) (144159294798806181629) := rfl
  have hInt14 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 144159294798806181629 = (54870562618750000000 : Int) * 144159294798806181629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P02AtanMagnitude) = q11EdgeS004G008082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P02AtanIndex_exact : atIdx q11EdgeS004G008082P02AtanReduced = q11EdgeS004G008082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P02AtanReduced = N3.frac (54870562618750000000) (144159294798806181629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (144159294798806181629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144159294798806181628 rfl
  have hInt12 : (1 : Int) * 144159294798806181629 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294805206151193818371 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (144159294798806181629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144159294798806181628 rfl
  have hInt24 : (3 : Int) * 144159294798806181629 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6486616553581455113 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (144159294798806181629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144159294798806181628 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (54870562618750000000 : Int) * 8 < (5 : Int) * 144159294798806181629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281831973044030908144 rfl
  have hBridge37 : q11EdgeS004G008082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G008082P02AtanIndex]
theorem q11EdgeS004G008082P02AtanRatio_exact : (q11EdgeS004G008082P02AtanReduced - (q11EdgeS004G008082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P02AtanReduced * ((q11EdgeS004G008082P02AtanIndex : Rat) / 4)) = q11EdgeS004G008082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P02AtanReduced = N3.frac (54870562618750000000) (144159294798806181629) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G008082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288318589597612363258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 2 - (1 : Int) * 144159294798806181629) * (288318589597612363258 : Int) = (-34418169561306181629 : Int) * 144159294798806181629 * 2 := rfl
  have hBridge16 : (q11EdgeS004G008082P02AtanReduced - ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-34418169561306181629) (288318589597612363258) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (1 : Int) * (144159294798806181629 : Int) = (27435281309375000000 : Int) * 144159294798806181629 * 2 := rfl
  have hBridge22 : (q11EdgeS004G008082P02AtanReduced * ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (27435281309375000000) (144159294798806181629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 144159294798806181629 + (27435281309375000000 : Int) * 1) * (144159294798806181629 : Int) = (171594576108181181629 : Int) * 1 * 144159294798806181629 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P02AtanReduced * ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (171594576108181181629) (144159294798806181629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (288318589597612363258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (144159294798806181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343189152216362363258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171594576108181181629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-34418169561306181629 : Int) * 144159294798806181629 * (343189152216362363258 : Int) = (-34418169561306181629 : Int) * 288318589597612363258 * (171594576108181181629 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P02AtanReduced - ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P02AtanReduced * ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-34418169561306181629) (343189152216362363258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P02AtanRatio = N3.frac (-34418169561306181629) (343189152216362363258) := rfl
  have hInt35 : (343189152216362363258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (343189152216362363258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-34418169561306181629 : Int) * 343189152216362363258 = (-34418169561306181629 : Int) * 343189152216362363258 := rfl
  have hBridge38 : ((q11EdgeS004G008082P02AtanReduced - ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P02AtanReduced * ((q11EdgeS004G008082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P02AtanDown_exact : rdn q11EdgeS004G008082P02AtanRatio = q11EdgeS004G008082P02AtanDown := by
  have hBridge1 : q11EdgeS004G008082P02AtanRatio = N3.frac (-34418169561306181629) (343189152216362363258) := rfl
  have hInt2 : 0 < (343189152216362363258 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-110269154474 : Int) * 343189152216362363258 ≤ (-34418169561306181629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125025316823206589188 rfl
  have hInt4 : (-34418169561306181629 : Int) * 1099511627776 < ((-110269154474 : Int)+1) * 343189152216362363258 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218163835393155774069 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P02AtanRatio) = N3.frac (-110269154474) 1099511627776 := root129_rdn_cert (-110269154474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110269154474 : Int) * 549755813888 = (-55134577237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P02AtanRatio) = q11EdgeS004G008082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P02AtanUp_exact : rup q11EdgeS004G008082P02AtanRatio = q11EdgeS004G008082P02AtanUp := by
  have hBridge1 : q11EdgeS004G008082P02AtanRatio = N3.frac (-34418169561306181629) (343189152216362363258) := rfl
  have hInt2 : 0 < (343189152216362363258 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-110269154473 : Int)-1) * 343189152216362363258 < (-34418169561306181629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125025316823206589187 rfl
  have hInt4 : (-34418169561306181629 : Int) * 1099511627776 ≤ (-110269154473 : Int) * 343189152216362363258 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218163835393155774070 rfl
  have hBridge5 : (rup q11EdgeS004G008082P02AtanRatio) = N3.frac (-110269154473) 1099511627776 := root129_rup_cert (-110269154473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P02AtanUp = N3.frac (-110269154473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110269154473 : Int) * 1099511627776 = (-110269154473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P02AtanRatio) = q11EdgeS004G008082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P02AtanH0 : Rat := ((8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G008082P02AtanH1 : Rat := ((9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G008082P02AtanH2 : Rat := ((18995261080335451465425166237817086267120829144297670547866408018537983437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G008082P02AtanH3 : Rat := ((8972881346019259764476801916597129068013470465935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G008082P02AtanH4 : Rat := ((3297187609476305763454463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G008082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P02AtanP1 : Rat := ((3039821607102718554169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G008082P02AtanP2 : Rat := ((9240515403008554609816003360536569787280561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G008082P02AtanP3 : Rat := ((28089518382830889490731554392002455753351204779481754112279208809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G008082P02AtanP4 : Rat := ((85387124913238350416542941279224974989350929059831937844190051213992226481099728474721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G008082P02AtanP5 : Rat := ((259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G008082P02AtanP6 : Rat := ((789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G008082P02AtanH6_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 6 0 = q11EdgeS004G008082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P02AtanH5_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 5 1 = q11EdgeS004G008082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3039821607102718554169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH6)) = q11EdgeS004G008082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P02AtanDown ^ 2) 5 0 q11EdgeS004G008082P02AtanH6 q11EdgeS004G008082P02AtanH5 q11EdgeS004G008082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_423dcd3c188f327f : q11EdgeS004G008082P02AtanH4 = N3.frac (3297187609476305763454463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanH4_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 4 2 = q11EdgeS004G008082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH4 = N3.frac (3297187609476305763454463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_423dcd3c188f327f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3039821607102718554169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3039821607102718554169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH5) = N3.frac (-3039821607102718554169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3039821607102718554169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3297187609476305763454463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH5)) = N3.frac (3297187609476305763454463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3297187609476305763454463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3297187609476305763454463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH5)) = q11EdgeS004G008082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P02AtanDown ^ 2) 4 1 q11EdgeS004G008082P02AtanH5 q11EdgeS004G008082P02AtanH4 q11EdgeS004G008082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b79bf4db9959e80 : q11EdgeS004G008082P02AtanH3 = N3.frac (8972881346019259764476801916597129068013470465935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanH3_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 3 3 = q11EdgeS004G008082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH3 = N3.frac (8972881346019259764476801916597129068013470465935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b79bf4db9959e80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P02AtanH4 = N3.frac (3297187609476305763454463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_423dcd3c188f327f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3039821607102718554169 : Int) * (3297187609476305763454463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10022862137957434558356855119267445158230306247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH4) = N3.frac (-10022862137957434558356855119267445158230306247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10022862137957434558356855119267445158230306247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8972881346019259764476801916597129068013470465935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH4)) = N3.frac (8972881346019259764476801916597129068013470465935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8972881346019259764476801916597129068013470465935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8972881346019259764476801916597129068013470465935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH4)) = q11EdgeS004G008082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P02AtanDown ^ 2) 3 2 q11EdgeS004G008082P02AtanH4 q11EdgeS004G008082P02AtanH3 q11EdgeS004G008082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_07d8006c2f814b36 : q11EdgeS004G008082P02AtanH2 = N3.frac (18995261080335451465425166237817086267120829144297670547866408018537983437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanH2_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 2 4 = q11EdgeS004G008082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH2 = N3.frac (18995261080335451465425166237817086267120829144297670547866408018537983437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_07d8006c2f814b36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P02AtanH3 = N3.frac (8972881346019259764476801916597129068013470465935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b79bf4db9959e80
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3039821607102718554169 : Int) * (8972881346019259764476801916597129068013470465935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-27275958593598270668795402482965657414728985311728196608821825966733015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH3) = N3.frac (-27275958593598270668795402482965657414728985311728196608821825966733015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-27275958593598270668795402482965657414728985311728196608821825966733015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18995261080335451465425166237817086267120829144297670547866408018537983437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH3)) = N3.frac (18995261080335451465425166237817086267120829144297670547866408018537983437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18995261080335451465425166237817086267120829144297670547866408018537983437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18995261080335451465425166237817086267120829144297670547866408018537983437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH3)) = q11EdgeS004G008082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P02AtanDown ^ 2) 2 3 q11EdgeS004G008082P02AtanH3 q11EdgeS004G008082P02AtanH2 q11EdgeS004G008082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54ec2bec8e208216 : q11EdgeS004G008082P02AtanH1 = N3.frac (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanH1_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 1 5 = q11EdgeS004G008082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH1 = N3.frac (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54ec2bec8e208216
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P02AtanH2 = N3.frac (18995261080335451465425166237817086267120829144297670547866408018537983437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_07d8006c2f814b36
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3039821607102718554169 : Int) * (18995261080335451465425166237817086267120829144297670547866408018537983437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-57742205064561033926933968303325624717391914424634376663298569033861350141428373066857509298853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH2) = N3.frac (-57742205064561033926933968303325624717391914424634376663298569033861350141428373066857509298853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-57742205064561033926933968303325624717391914424634376663298569033861350141428373066857509298853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH2)) = N3.frac (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH2)) = q11EdgeS004G008082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P02AtanDown ^ 2) 1 4 q11EdgeS004G008082P02AtanH2 q11EdgeS004G008082P02AtanH1 q11EdgeS004G008082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5102db2fa7d38ff4 : q11EdgeS004G008082P02AtanH0 = N3.frac (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanH0_exact : hsum (-q11EdgeS004G008082P02AtanDown ^ 2) 0 6 = q11EdgeS004G008082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge8 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (-3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P02AtanH0 = N3.frac (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5102db2fa7d38ff4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P02AtanH1 = N3.frac (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54ec2bec8e208216
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3039821607102718554169 : Int) * (9579230554656732501878730370078833329837778879801670112746205560007794053282945983482053468872027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-29119152019464094639855980165387517109180526101900637217259593760028016904740478058726951590694691880969074660728330563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH1) = N3.frac (-29119152019464094639855980165387517109180526101900637217259593760028016904740478058726951590694691880969074660728330563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-29119152019464094639855980165387517109180526101900637217259593760028016904740478058726951590694691880969074660728330563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH1)) = N3.frac (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P02AtanDown ^ 2)) * q11EdgeS004G008082P02AtanH1)) = q11EdgeS004G008082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P02AtanDown ^ 2) 0 5 q11EdgeS004G008082P02AtanH1 q11EdgeS004G008082P02AtanH0 q11EdgeS004G008082P02AtanH1_exact hBridge33
theorem q11EdgeS004G008082P02AtanP0_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b3c907ef6141cfb7 : q11EdgeS004G008082P02AtanP1 = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanP1_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP1 = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b3c907ef6141cfb7
  have hBridge2 : q11EdgeS004G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge10 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3039821607102718554169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02AtanP0 * (q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3039821607102718554169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3039821607102718554169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P02AtanP0 * (q11EdgeS004G008082P02AtanDown ^ 2)) = q11EdgeS004G008082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02AtanDown ^ 2) 0 q11EdgeS004G008082P02AtanP0 q11EdgeS004G008082P02AtanP1 q11EdgeS004G008082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1494e4cf22a0d15 : q11EdgeS004G008082P02AtanP2 = N3.frac (9240515403008554609816003360536569787280561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanP2_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP2 = N3.frac (9240515403008554609816003360536569787280561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1494e4cf22a0d15
  have hBridge2 : q11EdgeS004G008082P02AtanP1 = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b3c907ef6141cfb7
  have hBridge3 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge10 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3039821607102718554169 : Int) * (3039821607102718554169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9240515403008554609816003360536569787280561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02AtanP1 * (q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (9240515403008554609816003360536569787280561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9240515403008554609816003360536569787280561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9240515403008554609816003360536569787280561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P02AtanP1 * (q11EdgeS004G008082P02AtanDown ^ 2)) = q11EdgeS004G008082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02AtanDown ^ 2) 1 q11EdgeS004G008082P02AtanP1 q11EdgeS004G008082P02AtanP2 q11EdgeS004G008082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_614fe22a08782316 : q11EdgeS004G008082P02AtanP3 = N3.frac (28089518382830889490731554392002455753351204779481754112279208809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanP3_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP3 = N3.frac (28089518382830889490731554392002455753351204779481754112279208809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_614fe22a08782316
  have hBridge2 : q11EdgeS004G008082P02AtanP2 = N3.frac (9240515403008554609816003360536569787280561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1494e4cf22a0d15
  have hBridge3 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge10 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9240515403008554609816003360536569787280561 : Int) * (3039821607102718554169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (28089518382830889490731554392002455753351204779481754112279208809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02AtanP2 * (q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (28089518382830889490731554392002455753351204779481754112279208809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28089518382830889490731554392002455753351204779481754112279208809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (28089518382830889490731554392002455753351204779481754112279208809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P02AtanP2 * (q11EdgeS004G008082P02AtanDown ^ 2)) = q11EdgeS004G008082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02AtanDown ^ 2) 2 q11EdgeS004G008082P02AtanP2 q11EdgeS004G008082P02AtanP3 q11EdgeS004G008082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd6ad857fef103bc : q11EdgeS004G008082P02AtanP4 = N3.frac (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanP4_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP4 = N3.frac (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd6ad857fef103bc
  have hBridge2 : q11EdgeS004G008082P02AtanP3 = N3.frac (28089518382830889490731554392002455753351204779481754112279208809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_614fe22a08782316
  have hBridge3 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge10 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28089518382830889490731554392002455753351204779481754112279208809 : Int) * (3039821607102718554169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02AtanP3 * (q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P02AtanP3 * (q11EdgeS004G008082P02AtanDown ^ 2)) = q11EdgeS004G008082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02AtanDown ^ 2) 3 q11EdgeS004G008082P02AtanP3 q11EdgeS004G008082P02AtanP4 q11EdgeS004G008082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12f59809e392cc11 : q11EdgeS004G008082P02AtanP5 = N3.frac (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanP5_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP5 = N3.frac (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12f59809e392cc11
  have hBridge2 : q11EdgeS004G008082P02AtanP4 = N3.frac (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd6ad857fef103bc
  have hBridge3 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge10 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85387124913238350416542941279224974989350929059831937844190051213992226481099728474721 : Int) * (3039821607102718554169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02AtanP4 * (q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P02AtanP4 * (q11EdgeS004G008082P02AtanDown ^ 2)) = q11EdgeS004G008082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02AtanDown ^ 2) 4 q11EdgeS004G008082P02AtanP4 q11EdgeS004G008082P02AtanP5 q11EdgeS004G008082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b80c4ef57922c5ff : q11EdgeS004G008082P02AtanP6 = N3.frac (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanP6_exact : (q11EdgeS004G008082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P02AtanP6 = N3.frac (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b80c4ef57922c5ff
  have hBridge2 : q11EdgeS004G008082P02AtanP5 = N3.frac (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12f59809e392cc11
  have hBridge3 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55134577237 : Int) * (-55134577237 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3039821607102718554169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P02AtanDown ^ 2) = (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanDown) := pow_two q11EdgeS004G008082P02AtanDown
  have hBridge10 : (q11EdgeS004G008082P02AtanDown ^ 2) = N3.frac (3039821607102718554169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259561627279640779952980326066390169014168205809382634052232740244214827644839876465833807810668820785661849 : Int) * (3039821607102718554169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P02AtanP5 * (q11EdgeS004G008082P02AtanDown ^ 2)) = N3.frac (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P02AtanP5 * (q11EdgeS004G008082P02AtanDown ^ 2)) = q11EdgeS004G008082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P02AtanDown ^ 2) 5 q11EdgeS004G008082P02AtanP5 q11EdgeS004G008082P02AtanP6 q11EdgeS004G008082P02AtanP5_exact hBridge19
def q11EdgeS004G008082P02AtanSeries : QI := ⟨((-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813 : Rat) / (45045 * 2 ^ 507)), ((-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G008082P02AtanShifted : QI := ⟨((654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G008082P02AtanPositive : QI := ⟨((434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103 : Rat) / (859165191650390625 * 2 ^ 507)), ((2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G008082P02AtanValue : QI := ⟨((1327224565469 : Rat) / 1099511627776), ((1327224565471 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3facaf718e35249f : q11EdgeS004G008082P02AtanSeries.lo = N3.frac (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e2e67258ecefb03 : q11EdgeS004G008082P02AtanSeries.hi = N3.frac (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanSeries_exact : atser q11EdgeS004G008082P02AtanRatio = q11EdgeS004G008082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P02AtanRatio q11EdgeS004G008082P02AtanDown q11EdgeS004G008082P02AtanUp q11EdgeS004G008082P02AtanH0 q11EdgeS004G008082P02AtanP6 q11EdgeS004G008082P02AtanSeries
    q11EdgeS004G008082P02AtanDown_exact q11EdgeS004G008082P02AtanUp_exact q11EdgeS004G008082P02AtanH0_exact q11EdgeS004G008082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P02AtanDown = N3.frac (-55134577237) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082P02AtanUp = N3.frac (-110269154473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P02AtanH0 = N3.frac (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5102db2fa7d38ff4
  have hBridge7 : q11EdgeS004G008082P02AtanP6 = N3.frac (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b80c4ef57922c5ff
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-55134577237 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55134577236 rfl
  have hBridge11 : q11EdgeS004G008082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-55134577237 : Int) * (8708669742092975615475143952442460280305302454516516815866953951565503243142480947128500733092584200624308748469711185597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-480148824526950034106571936699632281122797368119186575876625879758510595623813106375257237032704205481246854312238096917380638455489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanH0) = N3.frac (-480148824526950034106571936699632281122797368119186575876625879758510595623813106375257237032704205481246854312238096917380638455489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082P02AtanDown) = N3.frac (55134577237) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55134577237) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55134577237 : Int) * (789021042979394469171319608788979771157692182417955156499459660971524862528735865598361889798043464810817324949762702775023198481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) = N3.frac (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) / (13 : Rat)) = N3.frac (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-480148824526950034106571936699632281122797368119186575876625879758510595623813106375257237032704205481246854312238096917380638455489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanH0) - (((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) / (13 : Rat))) = N3.frac (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-480148824526950034106571936699632281122797368119186575876625879758510595623813106375257237032704205481246854312238096917380638455489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (43502341635765720960016736355988629227324364538193841991621881226600371990756394713804934833747509742095099395540418880971390771117475576997 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1886509011491641722642124063974032872797161566647837574101692740392960265109370818575177741792874700426730420088414882946194393526095610590282424075721255603 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanH0) + (((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) / (13 : Rat))) = N3.frac (-1886509011491641722642124063974032872797161566647837574101692740392960265109370818575177741792874700426730420088414882946194393526095610590282424075721255603) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-110269154473 : Int) * 549755813888 - (-55134577237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G008082P02AtanUp - q11EdgeS004G008082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1886509011491641722642124063974032872797161566647837574101692740392960265109370818575177741792874700426730420088414882946194393526095610590282424075721255603 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanH0) + (((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P02AtanUp - q11EdgeS004G008082P02AtanDown)) = N3.frac (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082P02AtanSeries.lo = N3.frac (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3facaf718e35249f
  have hBridge53 : q11EdgeS004G008082P02AtanSeries.hi = N3.frac (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e2e67258ecefb03
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanH0) - (((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) / (13 : Rat))) = q11EdgeS004G008082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082P02AtanDown * q11EdgeS004G008082P02AtanH0) + (((-q11EdgeS004G008082P02AtanDown) * q11EdgeS004G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P02AtanUp - q11EdgeS004G008082P02AtanDown)) = q11EdgeS004G008082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a7af30c9a213f814 : q11EdgeS004G008082P02AtanShifted.lo = N3.frac (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd66048ffbc278f6 : q11EdgeS004G008082P02AtanShifted.hi = N3.frac (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanShifted_exact : atanS q11EdgeS004G008082P02AtanReduced = q11EdgeS004G008082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P02AtanReduced q11EdgeS004G008082P02AtanRatio q11EdgeS004G008082P02AtanIndex q11EdgeS004G008082P02AtanSeries q11EdgeS004G008082P02AtanShifted
    q11EdgeS004G008082P02AtanIndex_exact q11EdgeS004G008082P02AtanRatio_exact q11EdgeS004G008082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P02AtanSeries.lo = N3.frac (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3facaf718e35249f
  have hBridge9 : q11EdgeS004G008082P02AtanSeries.hi = N3.frac (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e2e67258ecefb03
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1886509011491943193869659920420285788780108567848382931947942423717962204746271159153073683608241368625128290330927601985005488628940742328326268181469844813 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G008082P02AtanSeries.lo) = N3.frac (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1886509011474476297416418025148033843595985641813554663538174231421957979312700302220790981251087690122470777041430702756696864067071507310927743800865073843 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G008082P02AtanSeries.hi) = N3.frac (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P02AtanShifted.lo = N3.frac (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7af30c9a213f814
  have hBridge21 : q11EdgeS004G008082P02AtanShifted.hi = N3.frac (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd66048ffbc278f6
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G008082P02AtanSeries.lo) = q11EdgeS004G008082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G008082P02AtanSeries.hi) = q11EdgeS004G008082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c6e5fde364d18653 : q11EdgeS004G008082P02AtanPositive.lo = N3.frac (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daafb1e7d1e00c8a : q11EdgeS004G008082P02AtanPositive.hi = N3.frac (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P02AtanPositive_exact : atanP q11EdgeS004G008082P02AtanMagnitude = q11EdgeS004G008082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P02AtanMagnitude q11EdgeS004G008082P02AtanReduced q11EdgeS004G008082P02AtanShifted q11EdgeS004G008082P02AtanPositive
    q11EdgeS004G008082P02AtanReduced_exact q11EdgeS004G008082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P02AtanMagnitude = N3.frac (144159294798806181629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (144159294798806181629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89288732180056181628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P02AtanShifted.lo = N3.frac (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7af30c9a213f814
  have hBridge24 : q11EdgeS004G008082P02AtanShifted.hi = N3.frac (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd66048ffbc278f6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (130923907778563163361845701332469908233498669596796502103545467775470260949388772142945370411816761773756270292358601566779731258624813870979232836394955886043280035835993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P02AtanShifted.hi) = N3.frac (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (654619538891150043753950159656158744874943244351893947886344127899854443606293870731092221211619066698044916844080423874181580852741631098401582113559445192750431142006339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P02AtanShifted.lo) = N3.frac (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P02AtanPositive.lo = N3.frac (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6e5fde364d18653
  have hBridge46 : q11EdgeS004G008082P02AtanPositive.hi = N3.frac (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daafb1e7d1e00c8a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P02AtanShifted.hi) = q11EdgeS004G008082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P02AtanShifted.lo) = q11EdgeS004G008082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P02AtanValue_exact : atanI q11EdgeS004G008082P02AtanArgument = q11EdgeS004G008082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P02AtanArgument q11EdgeS004G008082P02AtanMagnitude q11EdgeS004G008082P02AtanPositive q11EdgeS004G008082P02AtanValue
    q11EdgeS004G008082P02AtanMagnitude_exact q11EdgeS004G008082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P02AtanArgument = N3.frac (144159294798806181629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (144159294798806181629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144159294798806181629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P02AtanPositive.lo = N3.frac (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6e5fde364d18653
  have hBridge10 : q11EdgeS004G008082P02AtanPositive.hi = N3.frac (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daafb1e7d1e00c8a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1327224565469 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218000240862759617588943715237933013226457437730707484811684681944196162438123675748494421417690722733857383507193617970626436579993902705218576040062393553964986875772928 rfl
  have hInt13 : (434539299703382562467572478058775171281380061212088423626136717934310431291448670547694423233200019268398925654854608745970005446935051739545761596676698023709769762312103 : Int) * 1099511627776 < ((1327224565469 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141984817566639089771271445635111917954203306810332196443869174686395504698225360688802700918296466618832291020457611029886725825058361772533336863412806446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P02AtanPositive.lo) = N3.frac (1327224565469) 1099511627776 := root129_rdn_cert (1327224565469 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1327224565471 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1121612765576494635905727620239341844612052230473474001124426174572288454701491126773524862094628974532645069891775169819789270245910643287810019015444016577758799956279295 rfl
  have hInt17 : (2172696498518578585402140363760801620383455788714356804041583319262575009629282189137871538691873564423663490950385307423384344538248977679236219111925130967958615671321021 : Int) * 1099511627776 ≤ (1327224565471 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 678312526570498900895348184125882811291251492231724405153343108580669880980254055412960749585306972230803302746480975182776541779350679100949545501931983422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G008082P02AtanPositive.hi) = N3.frac (1327224565471) 1099511627776 := root129_rup_cert (1327224565471 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P02AtanValue.lo = N3.frac (1327224565469) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082P02AtanValue.hi = N3.frac (1327224565471) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1327224565469 : Int) * 1099511627776 = (1327224565469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P02AtanPositive.lo) = q11EdgeS004G008082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1327224565471 : Int) * 1099511627776 = (1327224565471 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P02AtanPositive.hi) = q11EdgeS004G008082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P02 : EV := ⟨⟨((1443256967 : Rat) / 17179869184), ((23092111473 : Rat) / 274877906944)⟩, ⟨((649103803185 : Rat) / 1099511627776), ((324551901593 : Rat) / 549755813888)⟩, ⟨((1327224565469 : Rat) / 1099511627776), ((1327224565471 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082P02AtU_exact : edge q11EdgeS004G008082P02U q11EdgeS004G008082Y = q11EdgeS004G008082P02 := by
  refine q11Edge082_exact q11EdgeS004G008082P02U q11EdgeS004G008082Y q11EdgeS004G008082P02LogArgument q11EdgeS004G008082P02AtanArgument q11EdgeS004G008082P02LogValue q11EdgeS004G008082P02AtanValue q11EdgeS004G008082P02
    q11EdgeS004G008082P02LogArgument_exact q11EdgeS004G008082P02AtanArgument_exact q11EdgeS004G008082P02LogValue_exact q11EdgeS004G008082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P02U = N3.frac (144159294798806181629) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (144159294798806181629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144159294798806181629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P02LogValue.lo = N3.frac (649103803185) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G008082P02LogValue.hi = N3.frac (324551901593) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (649103803185 : Int) * (1099511627776 : Int) = (649103803185 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) = N3.frac (649103803185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (324551901593 : Int) * (549755813888 : Int) = (324551901593 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) = N3.frac (324551901593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P02AtanValue.lo = N3.frac (1327224565469) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082P02AtanValue.hi = N3.frac (1327224565471) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((649103803185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-450407824591 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) - (1 : Rat)) = N3.frac (-450407824591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (144159294798806181629 : Int) * (-450407824591 : Int) * (93979463081815387289398804480000 : Int) = (-64930474364902953291361118638739 : Int) * 85473823748375605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) - (1 : Rat))) = N3.frac (-64930474364902953291361118638739) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1327224565469 : Int) * (1174743288522692341117485056 : Int) = (910319482858875293274296875 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.lo) = N3.frac (910319482858875293274296875) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-64930474364902953291361118638739 : Int) * 1174743288522692341117485056 + (910319482858875293274296875 : Int) * 93979463081815387289398804480000) * (93979463081815387289398804480000 : Int) = (7895084263807070170582631361261 : Int) * 93979463081815387289398804480000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.lo)) = N3.frac (7895084263807070170582631361261) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((324551901593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-225203912295 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) - (1 : Rat)) = N3.frac (-225203912295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (9397946308181538728939880448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (144159294798806181629 : Int) * (-225203912295 : Int) * (9397946308181538728939880448000 : Int) = (-6493047436475879399656231245711 : Int) * 85473823748375605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) - (1 : Rat))) = N3.frac (-6493047436475879399656231245711) (9397946308181538728939880448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69102546383687784771616768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1327224565471 : Int) * (69102546383687784771616768 : Int) = (53548204874132179843515625 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.hi) = N3.frac (53548204874132179843515625) (69102546383687784771616768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9397946308181538728939880448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69102546383687784771616768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (9397946308181538728939880448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6493047436475879399656231245711 : Int) * 69102546383687784771616768 + (53548204874132179843515625 : Int) * 9397946308181538728939880448000) * (9397946308181538728939880448000 : Int) = (789508426406097059061893754289 : Int) * 9397946308181538728939880448000 * 69102546383687784771616768 := rfl
  have hBridge77 : ((q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.hi)) = N3.frac (789508426406097059061893754289) (9397946308181538728939880448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (93979463081815387289398804480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (92368445888 : Int) * 93979463081815387289398804480000 ≤ (7895084263807070170582631361261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71236008428166530670656839745536 rfl
  have hInt80 : (7895084263807070170582631361261 : Int) * 1099511627776 < ((92368445888 : Int)+1) * 93979463081815387289398804480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22743454653648856618741964734463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.lo))) = N3.frac (92368445888) 1099511627776 := root129_rdn_cert (92368445888 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9397946308181538728939880448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((92368445892 : Int)-1) * 9397946308181538728939880448000 < (789508426406097059061893754289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6846408330984950358369332363263 rfl
  have hInt84 : (789508426406097059061893754289 : Int) * 1099511627776 ≤ (92368445892 : Int) * 9397946308181538728939880448000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2551537977196588370570548084736 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.hi))) = N3.frac (92368445892) 1099511627776 := root129_rup_cert (92368445892 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P02.g.lo = N3.frac (1443256967) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (92368445888 : Int) * 17179869184 = (1443256967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.lo))) = q11EdgeS004G008082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P02.g.hi = N3.frac (23092111473) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (92368445892 : Int) * 274877906944 = (23092111473 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P02AtanValue.hi))) = q11EdgeS004G008082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P02.l.lo = N3.frac (649103803185) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (649103803185 : Int) * 1099511627776 = (649103803185 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.lo) = q11EdgeS004G008082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P02.l.hi = N3.frac (324551901593) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (324551901593 : Int) * 549755813888 = (324551901593 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P02LogValue.hi) = q11EdgeS004G008082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P02.a.lo = N3.frac (1327224565469) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1327224565469 : Int) * 1099511627776 = (1327224565469 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082P02AtanValue.lo = q11EdgeS004G008082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P02.a.hi = N3.frac (1327224565471) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1327224565471 : Int) * 1099511627776 = (1327224565471 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082P02AtanValue.hi = q11EdgeS004G008082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P02_exact : edge (q11EdgeS004G008082X - pinnedEdge 2) q11EdgeS004G008082Y = q11EdgeS004G008082P02 := by
  rw [q11EdgeS004G008082P02U_exact]
  exact q11EdgeS004G008082P02AtU_exact

end Li2Lean.P0.Q11Data
end
