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
def q11EdgeS004G008082P08U : Rat := ((80053926987524477879 : Rat) / 85473823748375605000)
def q11EdgeS004G008082P08LogArgument : Rat := ((9419409868222064783684362818191560338641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082P08AtanArgument : Rat := ((80053926987524477879 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082P08U_exact : q11EdgeS004G008082X - pinnedEdge 8 = q11EdgeS004G008082P08U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (40 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (80053926987524477879 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 8) = N3.frac (80053926987524477879) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P08U = N3.frac (80053926987524477879) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80053926987524477879 : Int) * 85473823748375605000 = (80053926987524477879 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 8) = q11EdgeS004G008082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P08LogArgument_exact : q11EdgeS004G008082P08U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P08LogArgument := by
  have hBridge1 : q11EdgeS004G008082P08U = N3.frac (80053926987524477879) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80053926987524477879 : Int) * (80053926987524477879 : Int) * (7305774546168377558641876159116025000000 : Int) = (6408631226123899925832800318191560338641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082P08U * q11EdgeS004G008082P08U) = N3.frac (6408631226123899925832800318191560338641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08U ^ 2) = (q11EdgeS004G008082P08U * q11EdgeS004G008082P08U) := pow_two q11EdgeS004G008082P08U
  have hBridge8 : (q11EdgeS004G008082P08U ^ 2) = N3.frac (6408631226123899925832800318191560338641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6408631226123899925832800318191560338641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (9419409868222064783684362818191560338641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P08U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P08LogArgument = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9419409868222064783684362818191560338641 : Int) * 7305774546168377558641876159116025000000 = (9419409868222064783684362818191560338641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P08U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P08AtanArgument_exact : q11EdgeS004G008082P08U / q11EdgeS004G008082Y = q11EdgeS004G008082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P08U = N3.frac (80053926987524477879) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80053926987524477879 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (80053926987524477879 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P08U / q11EdgeS004G008082Y) = N3.frac (80053926987524477879) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P08AtanArgument = N3.frac (80053926987524477879) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80053926987524477879 : Int) * 54870562618750000000 = (80053926987524477879 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P08U / q11EdgeS004G008082Y) = q11EdgeS004G008082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P08LogK : Int := 0
def q11EdgeS004G008082P08LogDown : Rat := ((1417611590865 : Rat) / 1099511627776)
def q11EdgeS004G008082P08LogUp : Rat := ((708805795433 : Rat) / 549755813888)
def q11EdgeS004G008082P08LogY : Rat := ((318099963089 : Rat) / 2517123218641)
theorem q11EdgeS004G008082P08LogK_exact : logRed q11EdgeS004G008082P08LogArgument = q11EdgeS004G008082P08LogK := by
  have hBridge1 : q11EdgeS004G008082P08LogArgument = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (845511890871298205056510306158588926961 : Int) * 9419409868222064783684362818191560338641 + (-1090127131386658985580570731582192614319 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P08LogArgument.num = (9419409868222064783684362818191560338641 : Int) ∧ q11EdgeS004G008082P08LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (845511890871298205056510306158588926961) (-1090127131386658985580570731582192614319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9419409868222064783684362818191560338641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9419409868222064783684362818191560338641 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9419409868222064783684362818191560338641 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9419409868222064783684362818191560338641 : Int) * 1 * (7305774546168377558641876159116025000000 : Int) = (9419409868222064783684362818191560338641 : Int) * 7305774546168377558641876159116025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P08LogArgument / pow2z (0 : Int)) = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9419409868222064783684362818191560338641 : Int) * 3 ≤ (4 : Int) * 7305774546168377558641876159116025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964868580007315883514416181889418984077 rfl
  have hBridge42 : (q11EdgeS004G008082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt45 : (2 : Int) * 7305774546168377558641876159116025000000 ≤ (9419409868222064783684362818191560338641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13646680512329439233769336136342631015923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9419409868222064783684362818191560338641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G008082P08LogDown_exact : rdn (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK) = q11EdgeS004G008082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogArgument = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9419409868222064783684362818191560338641 : Int) * 1 * (7305774546168377558641876159116025000000 : Int) = (9419409868222064783684362818191560338641 : Int) * 7305774546168377558641876159116025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK) = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7305774546168377558641876159116025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1417611590865 : Int) * 7305774546168377558641876159116025000000 ≤ (9419409868222064783684362818191560338641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3383004286244198094389180159376076692416 rfl
  have hInt18 : (9419409868222064783684362818191560338641 : Int) * 1099511627776 < ((1417611590865 : Int)+1) * 7305774546168377558641876159116025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3922770259924179464252695999739948307583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK)) = N3.frac (1417611590865) 1099511627776 := root129_rdn_cert (1417611590865 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P08LogDown = N3.frac (1417611590865) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1417611590865 : Int) * 1099511627776 = (1417611590865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK)) = q11EdgeS004G008082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P08LogUp_exact : rup (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK) = q11EdgeS004G008082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogArgument = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9419409868222064783684362818191560338641 : Int) * 1 * (7305774546168377558641876159116025000000 : Int) = (9419409868222064783684362818191560338641 : Int) * 7305774546168377558641876159116025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK) = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7305774546168377558641876159116025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1417611590866 : Int)-1) * 7305774546168377558641876159116025000000 < (9419409868222064783684362818191560338641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3383004286244198094389180159376076692415 rfl
  have hInt18 : (9419409868222064783684362818191560338641 : Int) * 1099511627776 ≤ (1417611590866 : Int) * 7305774546168377558641876159116025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3922770259924179464252695999739948307584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK)) = N3.frac (1417611590866) 1099511627776 := root129_rup_cert (1417611590866 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P08LogUp = N3.frac (708805795433) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1417611590866 : Int) * 549755813888 = (708805795433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P08LogArgument / pow2z q11EdgeS004G008082P08LogK)) = q11EdgeS004G008082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P08LogY_exact : logCoordinate q11EdgeS004G008082P08LogDown = q11EdgeS004G008082P08LogY := by
  have hBridge1 : q11EdgeS004G008082P08LogDown = N3.frac (1417611590865) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1417611590865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (318099963089 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P08LogDown - (1 : Rat)) = N3.frac (318099963089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1417611590865 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2517123218641 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P08LogDown + (1 : Rat)) = N3.frac (2517123218641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318099963089 : Int) * 1099511627776 * (2517123218641 : Int) = (318099963089 : Int) * 1099511627776 * (2517123218641 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P08LogDown - (1 : Rat)) / (q11EdgeS004G008082P08LogDown + (1 : Rat))) = N3.frac (318099963089) (2517123218641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P08LogDown = ((q11EdgeS004G008082P08LogDown - (1 : Rat)) / (q11EdgeS004G008082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P08LogDown = N3.frac (318099963089) (2517123218641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt23 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (318099963089 : Int) * 2517123218641 = (318099963089 : Int) * 2517123218641 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P08LogDown = q11EdgeS004G008082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P08LogH0 : Rat := ((35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948 : Rat) / 35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465)
def q11EdgeS004G008082P08LogH1 : Rat := ((1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323 : Rat) / 5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265)
def q11EdgeS004G008082P08LogH2 : Rat := ((178298582907010208660572567511902152314215284028817719921595334865707057978208 : Rat) / 881312831520045563159450041188423919884279203537979711725980242722464859689065)
def q11EdgeS004G008082P08LogH3 : Rat := ((4024241852343311248840891950770289869074779882029999 : Rat) / 27819616414744226258362081759809969602771611904355573)
def q11EdgeS004G008082P08LogH4 : Rat := ((70605690554692910850552980 : Rat) / 627255020484341121498801219)
def q11EdgeS004G008082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P08LogP1 : Rat := ((101187586517223162421921 : Rat) / 6335909297821627489886881)
def q11EdgeS004G008082P08LogP2 : Rat := ((10238927665180522725039998691144871646421330241 : Rat) / 40143746630222548713365197344603130739930175908161)
def q11EdgeS004G008082P08LogP3 : Rat := ((1036052378964043895558905085078785166362633146808310027425976118612961 : Rat) / 254347137523822673350490632377611520890123868264929209733327631377334735841)
def q11EdgeS004G008082P08LogP4 : Rat := ((104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081 : Rat) / 1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921)
def q11EdgeS004G008082P08LogP5 : Rat := ((10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601 : Rat) / 10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401)
def q11EdgeS004G008082P08LogP6 : Rat := ((1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521 : Rat) / 64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281)
theorem q11EdgeS004G008082P08LogH6_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 6 0 = q11EdgeS004G008082P08LogH6 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P08LogH5_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 5 1 = q11EdgeS004G008082P08LogH5 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101187586517223162421921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6335909297821627489886881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH6)) = q11EdgeS004G008082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 5 0 q11EdgeS004G008082P08LogH6 q11EdgeS004G008082P08LogH5 q11EdgeS004G008082P08LogH6_exact hBridge32
theorem q11EdgeS004G008082P08LogH4_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 4 2 = q11EdgeS004G008082P08LogH4 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH4 = N3.frac (70605690554692910850552980) (627255020484341121498801219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69695002276037902388755691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101187586517223162421921 : Int) * (1 : Int) * (69695002276037902388755691 : Int) = (101187586517223162421921 : Int) * 6335909297821627489886881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH5) = N3.frac (101187586517223162421921) (69695002276037902388755691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69695002276037902388755691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (627255020484341121498801219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69695002276037902388755691 + (101187586517223162421921 : Int) * 9) * (627255020484341121498801219 : Int) = (70605690554692910850552980 : Int) * 9 * 69695002276037902388755691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH5)) = N3.frac (70605690554692910850552980) (627255020484341121498801219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (627255020484341121498801219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (627255020484341121498801219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70605690554692910850552980 : Int) * 627255020484341121498801219 = (70605690554692910850552980 : Int) * 627255020484341121498801219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH5)) = q11EdgeS004G008082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 4 1 q11EdgeS004G008082P08LogH5 q11EdgeS004G008082P08LogH4 q11EdgeS004G008082P08LogH5_exact hBridge32
theorem q11EdgeS004G008082P08LogH3_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 3 3 = q11EdgeS004G008082P08LogH3 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH3 = N3.frac (4024241852343311248840891950770289869074779882029999) (27819616414744226258362081759809969602771611904355573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P08LogH4 = N3.frac (70605690554692910850552980) (627255020484341121498801219) := rfl
  have hInt19 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (627255020484341121498801219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3974230916392032322623154537115709943253087414907939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101187586517223162421921 : Int) * (70605690554692910850552980 : Int) * (3974230916392032322623154537115709943253087414907939 : Int) = (7144419421611275173962487664939989403098923874580 : Int) * 6335909297821627489886881 * 627255020484341121498801219 := rfl
  have hBridge23 : ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH4) = N3.frac (7144419421611275173962487664939989403098923874580) (3974230916392032322623154537115709943253087414907939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3974230916392032322623154537115709943253087414907939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27819616414744226258362081759809969602771611904355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3974230916392032322623154537115709943253087414907939 + (7144419421611275173962487664939989403098923874580 : Int) * 7) * (27819616414744226258362081759809969602771611904355573 : Int) = (4024241852343311248840891950770289869074779882029999 : Int) * 7 * 3974230916392032322623154537115709943253087414907939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH4)) = N3.frac (4024241852343311248840891950770289869074779882029999) (27819616414744226258362081759809969602771611904355573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27819616414744226258362081759809969602771611904355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27819616414744226258362081759809969602771611904355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4024241852343311248840891950770289869074779882029999 : Int) * 27819616414744226258362081759809969602771611904355573 = (4024241852343311248840891950770289869074779882029999 : Int) * 27819616414744226258362081759809969602771611904355573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH4)) = q11EdgeS004G008082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 3 2 q11EdgeS004G008082P08LogH4 q11EdgeS004G008082P08LogH3 q11EdgeS004G008082P08LogH4_exact hBridge32
theorem q11EdgeS004G008082P08LogH2_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 2 4 = q11EdgeS004G008082P08LogH2 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH2 = N3.frac (178298582907010208660572567511902152314215284028817719921595334865707057978208) (881312831520045563159450041188423919884279203537979711725980242722464859689065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P08LogH3 = N3.frac (4024241852343311248840891950770289869074779882029999) (27819616414744226258362081759809969602771611904355573) := rfl
  have hInt19 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27819616414744226258362081759809969602771611904355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176262566304009112631890008237684783976855840707595942345196048544492971937813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101187586517223162421921 : Int) * (4024241852343311248840891950770289869074779882029999 : Int) * (176262566304009112631890008237684783976855840707595942345196048544492971937813 : Int) = (407203320600219205736511854843473667471888664244355515279857264242817208079 : Int) * 6335909297821627489886881 * 27819616414744226258362081759809969602771611904355573 := rfl
  have hBridge23 : ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH3) = N3.frac (407203320600219205736511854843473667471888664244355515279857264242817208079) (176262566304009112631890008237684783976855840707595942345196048544492971937813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176262566304009112631890008237684783976855840707595942345196048544492971937813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (881312831520045563159450041188423919884279203537979711725980242722464859689065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176262566304009112631890008237684783976855840707595942345196048544492971937813 + (407203320600219205736511854843473667471888664244355515279857264242817208079 : Int) * 5) * (881312831520045563159450041188423919884279203537979711725980242722464859689065 : Int) = (178298582907010208660572567511902152314215284028817719921595334865707057978208 : Int) * 5 * 176262566304009112631890008237684783976855840707595942345196048544492971937813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH3)) = N3.frac (178298582907010208660572567511902152314215284028817719921595334865707057978208) (881312831520045563159450041188423919884279203537979711725980242722464859689065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (881312831520045563159450041188423919884279203537979711725980242722464859689065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (881312831520045563159450041188423919884279203537979711725980242722464859689065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178298582907010208660572567511902152314215284028817719921595334865707057978208 : Int) * 881312831520045563159450041188423919884279203537979711725980242722464859689065 = (178298582907010208660572567511902152314215284028817719921595334865707057978208 : Int) * 881312831520045563159450041188423919884279203537979711725980242722464859689065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH3)) = q11EdgeS004G008082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 2 3 q11EdgeS004G008082P08LogH3 q11EdgeS004G008082P08LogH2 q11EdgeS004G008082P08LogH3_exact hBridge32
theorem q11EdgeS004G008082P08LogH1_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 1 5 = q11EdgeS004G008082P08LogH1 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH1 = N3.frac (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323) (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P08LogH2 = N3.frac (178298582907010208660572567511902152314215284028817719921595334865707057978208) (881312831520045563159450041188423919884279203537979711725980242722464859689065) := rfl
  have hInt19 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (881312831520045563159450041188423919884279203537979711725980242722464859689065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101187586517223162421921 : Int) * (178298582907010208660572567511902152314215284028817719921595334865707057978208 : Int) * (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) = (18041603283801382398230519972761187408121700186933734273569568276123263770706183300968056462919497568 : Int) * 6335909297821627489886881 * 881312831520045563159450041188423919884279203537979711725980242722464859689065 := rfl
  have hBridge23 : ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH2) = N3.frac (18041603283801382398230519972761187408121700186933734273569568276123263770706183300968056462919497568) (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 + (18041603283801382398230519972761187408121700186933734273569568276123263770706183300968056462919497568 : Int) * 3) * (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) = (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323 : Int) * 3 * 5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH2)) = N3.frac (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323) (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323 : Int) * 5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 = (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323 : Int) * 5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH2)) = q11EdgeS004G008082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 1 4 q11EdgeS004G008082P08LogH2 q11EdgeS004G008082P08LogH1 q11EdgeS004G008082P08LogH2_exact hBridge32
theorem q11EdgeS004G008082P08LogH0_exact : hsum (q11EdgeS004G008082P08LogY ^ 2) 0 6 = q11EdgeS004G008082P08LogH0 := by
  have hBridge1 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt2 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge6 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge8 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P08LogH0 = N3.frac (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948) (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P08LogH1 = N3.frac (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323) (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265) := rfl
  have hInt19 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101187586517223162421921 : Int) * (1879347657789588774082388821282223659353120134514043412670482150707759824726261474281071774440813716323 : Int) * (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) = (190166653718524722834257569471771516608688737325520095144474569867203760902804083377554215523169027245785702631395637330716483 : Int) * 6335909297821627489886881 * 5583918163517362175052474903928387415834995302981329035190737747294909682866665872940311153933682656265 := rfl
  have hBridge23 : ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH1) = N3.frac (190166653718524722834257569471771516608688737325520095144474569867203760902804083377554215523169027245785702631395637330716483) (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 + (190166653718524722834257569471771516608688737325520095144474569867203760902804083377554215523169027245785702631395637330716483 : Int) * 1) * (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) = (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948 : Int) * 1 * 35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH1)) = N3.frac (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948) (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948 : Int) * 35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 = (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948 : Int) * 35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P08LogY ^ 2) * q11EdgeS004G008082P08LogH1)) = q11EdgeS004G008082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 0 5 q11EdgeS004G008082P08LogH1 q11EdgeS004G008082P08LogH0 q11EdgeS004G008082P08LogH1_exact hBridge32
theorem q11EdgeS004G008082P08LogP0_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P08LogP0 := by
  have hBridge1 : q11EdgeS004G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P08LogP1_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P08LogP1 := by
  have hBridge1 : q11EdgeS004G008082P08LogP1 = N3.frac (101187586517223162421921) (6335909297821627489886881) := rfl
  have hBridge2 : q11EdgeS004G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt4 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge8 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge10 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (101187586517223162421921 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 1 * 6335909297821627489886881 := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogP0 * (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101187586517223162421921 : Int) * 6335909297821627489886881 = (101187586517223162421921 : Int) * 6335909297821627489886881 := rfl
  have hBridge19 : (q11EdgeS004G008082P08LogP0 * (q11EdgeS004G008082P08LogY ^ 2)) = q11EdgeS004G008082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 0 q11EdgeS004G008082P08LogP0 q11EdgeS004G008082P08LogP1 q11EdgeS004G008082P08LogP0_exact hBridge19
theorem q11EdgeS004G008082P08LogP2_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P08LogP2 := by
  have hBridge1 : q11EdgeS004G008082P08LogP2 = N3.frac (10238927665180522725039998691144871646421330241) (40143746630222548713365197344603130739930175908161) := rfl
  have hBridge2 : q11EdgeS004G008082P08LogP1 = N3.frac (101187586517223162421921) (6335909297821627489886881) := rfl
  have hBridge3 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt4 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge8 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge10 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge9.trans hBridge8
  have hInt11 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40143746630222548713365197344603130739930175908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101187586517223162421921 : Int) * (101187586517223162421921 : Int) * (40143746630222548713365197344603130739930175908161 : Int) = (10238927665180522725039998691144871646421330241 : Int) * 6335909297821627489886881 * 6335909297821627489886881 := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogP1 * (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (10238927665180522725039998691144871646421330241) (40143746630222548713365197344603130739930175908161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40143746630222548713365197344603130739930175908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40143746630222548713365197344603130739930175908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10238927665180522725039998691144871646421330241 : Int) * 40143746630222548713365197344603130739930175908161 = (10238927665180522725039998691144871646421330241 : Int) * 40143746630222548713365197344603130739930175908161 := rfl
  have hBridge19 : (q11EdgeS004G008082P08LogP1 * (q11EdgeS004G008082P08LogY ^ 2)) = q11EdgeS004G008082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 1 q11EdgeS004G008082P08LogP1 q11EdgeS004G008082P08LogP2 q11EdgeS004G008082P08LogP1_exact hBridge19
theorem q11EdgeS004G008082P08LogP3_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P08LogP3 := by
  have hBridge1 : q11EdgeS004G008082P08LogP3 = N3.frac (1036052378964043895558905085078785166362633146808310027425976118612961) (254347137523822673350490632377611520890123868264929209733327631377334735841) := rfl
  have hBridge2 : q11EdgeS004G008082P08LogP2 = N3.frac (10238927665180522725039998691144871646421330241) (40143746630222548713365197344603130739930175908161) := rfl
  have hBridge3 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt4 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge8 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge10 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge9.trans hBridge8
  have hInt11 : (40143746630222548713365197344603130739930175908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254347137523822673350490632377611520890123868264929209733327631377334735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10238927665180522725039998691144871646421330241 : Int) * (101187586517223162421921 : Int) * (254347137523822673350490632377611520890123868264929209733327631377334735841 : Int) = (1036052378964043895558905085078785166362633146808310027425976118612961 : Int) * 40143746630222548713365197344603130739930175908161 * 6335909297821627489886881 := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogP2 * (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (1036052378964043895558905085078785166362633146808310027425976118612961) (254347137523822673350490632377611520890123868264929209733327631377334735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254347137523822673350490632377611520890123868264929209733327631377334735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254347137523822673350490632377611520890123868264929209733327631377334735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1036052378964043895558905085078785166362633146808310027425976118612961 : Int) * 254347137523822673350490632377611520890123868264929209733327631377334735841 = (1036052378964043895558905085078785166362633146808310027425976118612961 : Int) * 254347137523822673350490632377611520890123868264929209733327631377334735841 := rfl
  have hBridge19 : (q11EdgeS004G008082P08LogP2 * (q11EdgeS004G008082P08LogY ^ 2)) = q11EdgeS004G008082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 2 q11EdgeS004G008082P08LogP2 q11EdgeS004G008082P08LogP3 q11EdgeS004G008082P08LogP2_exact hBridge19
theorem q11EdgeS004G008082P08LogP4_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P08LogP4 := by
  have hBridge1 : q11EdgeS004G008082P08LogP4 = N3.frac (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081) (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921) := rfl
  have hBridge2 : q11EdgeS004G008082P08LogP3 = N3.frac (1036052378964043895558905085078785166362633146808310027425976118612961) (254347137523822673350490632377611520890123868264929209733327631377334735841) := rfl
  have hBridge3 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt4 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge8 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge10 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge9.trans hBridge8
  have hInt11 : (254347137523822673350490632377611520890123868264929209733327631377334735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036052378964043895558905085078785166362633146808310027425976118612961 : Int) * (101187586517223162421921 : Int) * (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 : Int) = (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081 : Int) * 254347137523822673350490632377611520890123868264929209733327631377334735841 * 6335909297821627489886881 := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogP3 * (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081) (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081 : Int) * 1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 = (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081 : Int) * 1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 := rfl
  have hBridge19 : (q11EdgeS004G008082P08LogP3 * (q11EdgeS004G008082P08LogY ^ 2)) = q11EdgeS004G008082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 3 q11EdgeS004G008082P08LogP3 q11EdgeS004G008082P08LogP4 q11EdgeS004G008082P08LogP3_exact hBridge19
theorem q11EdgeS004G008082P08LogP5_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P08LogP5 := by
  have hBridge1 : q11EdgeS004G008082P08LogP5 = N3.frac (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601) (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401) := rfl
  have hBridge2 : q11EdgeS004G008082P08LogP4 = N3.frac (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081) (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921) := rfl
  have hBridge3 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt4 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge8 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge10 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge9.trans hBridge8
  have hInt11 : (1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104835639732799070472179050114909900617280323995419767429921177332174255989224012543981118081 : Int) * (101187586517223162421921 : Int) * (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 : Int) = (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601 : Int) * 1611520393511504235224379481653214261424241068681480241036287950157261091736411507342081141106401921 * 6335909297821627489886881 := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogP4 * (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601) (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601 : Int) * 10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 = (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601 : Int) * 10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 := rfl
  have hBridge19 : (q11EdgeS004G008082P08LogP4 * (q11EdgeS004G008082P08LogY ^ 2)) = q11EdgeS004G008082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 4 q11EdgeS004G008082P08LogP4 q11EdgeS004G008082P08LogP5 q11EdgeS004G008082P08LogP4_exact hBridge19
theorem q11EdgeS004G008082P08LogP6_exact : (q11EdgeS004G008082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P08LogP6 := by
  have hBridge1 : q11EdgeS004G008082P08LogP6 = N3.frac (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521) (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281) := rfl
  have hBridge2 : q11EdgeS004G008082P08LogP5 = N3.frac (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601) (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401) := rfl
  have hBridge3 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hInt4 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge8 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge10 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge9.trans hBridge8
  have hInt11 : (10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10608065365551044081247206532884353394244925016302782518554165312400581539205285921471344123752305024719249443853601 : Int) * (101187586517223162421921 : Int) * (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 : Int) = (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521 : Int) * 10210447044878707616235396774380789821624722349689279261281251232249523067208271222230683972212880363527119493681593211098401 * 6335909297821627489886881 := rfl
  have hBridge15 : (q11EdgeS004G008082P08LogP5 * (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521) (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521 : Int) * 64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 = (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521 : Int) * 64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 := rfl
  have hBridge19 : (q11EdgeS004G008082P08LogP5 * (q11EdgeS004G008082P08LogY ^ 2)) = q11EdgeS004G008082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08LogY ^ 2) 5 q11EdgeS004G008082P08LogP5 q11EdgeS004G008082P08LogP6 q11EdgeS004G008082P08LogP5_exact hBridge19
def q11EdgeS004G008082P08LogPositive : QI := ⟨((34924251107 : Rat) / 137438953472), ((279394008867 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082P08LogPositive_exact : logPos q11EdgeS004G008082P08LogArgument q11EdgeS004G008082P08LogK = q11EdgeS004G008082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P08LogArgument q11EdgeS004G008082P08LogK q11EdgeS004G008082P08LogDown q11EdgeS004G008082P08LogUp q11EdgeS004G008082P08LogY q11EdgeS004G008082P08LogH0 q11EdgeS004G008082P08LogP6 q11EdgeS004G008082P08LogPositive
    q11EdgeS004G008082P08LogDown_exact q11EdgeS004G008082P08LogUp_exact q11EdgeS004G008082P08LogY_exact q11EdgeS004G008082P08LogH0_exact q11EdgeS004G008082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P08LogDown = N3.frac (1417611590865) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P08LogUp = N3.frac (708805795433) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P08LogY = N3.frac (318099963089) (2517123218641) := rfl
  have hBridge7 : q11EdgeS004G008082P08LogH0 = N3.frac (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948) (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465) := rfl
  have hBridge8 : q11EdgeS004G008082P08LogP6 = N3.frac (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521) (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1417611590865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1417611590864 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2517123218641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2517123218640 rfl
  have hInt15 : (0 : Int) * 2517123218641 ≤ (318099963089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318099963089 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G008082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (318099963089 : Int) * (35569365664223246613089907392701208248538351678998872735484010089611801188779463868406874179240799486867254748238116113786675948 : Int) * (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) = (11314613904888558715479643805856682571865752007290442593630072070055217540489553777501435829650365486815323875657304723578437743078804083372 : Int) * 2517123218641 * 35379199010504721890255649823229436731929662941673352640339535519744597427876659785029319963717630459621469045606720476455959465 := rfl
  have hBridge21 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0) = N3.frac (11314613904888558715479643805856682571865752007290442593630072070055217540489553777501435829650365486815323875657304723578437743078804083372) (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11314613904888558715479643805856682571865752007290442593630072070055217540489553777501435829650365486815323875657304723578437743078804083372 : Int) * (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) = (22629227809777117430959287611713365143731504014580885187260144140110435080979107555002871659300730973630647751314609447156875486157608166744 : Int) * 1 * 89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) = N3.frac (22629227809777117430959287611713365143731504014580885187260144140110435080979107555002871659300730973630647751314609447156875486157608166744) (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (162838909162426095704787683926003923223117058163088938882668407345497460349732697301448213152328978082999454778753924758741148999577574783743154154864414845695121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (318099963089 : Int) * (1073404531957054825909755137508724473543955125608581195973735929655146065109785817953421595078306748737408672666863070548457418906517187521 : Int) * (162838909162426095704787683926003923223117058163088938882668407345497460349732697301448213152328978082999454778753924758741148999577574783743154154864414845695121 : Int) = (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * 2517123218641 * 64692466366562363799157172897184795423082702778077877315070909646083526478596550305495543049933574999105202010149465106652296536964148214197249977281 := rfl
  have hBridge31 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) = N3.frac (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369) (162838909162426095704787683926003923223117058163088938882668407345497460349732697301448213152328978082999454778753924758741148999577574783743154154864414845695121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2517123218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (318099963089 : Int) * (318099963089 : Int) * (6335909297821627489886881 : Int) = (101187586517223162421921 : Int) * 2517123218641 * 2517123218641 := rfl
  have hBridge36 : (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) = N3.frac (101187586517223162421921) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G008082P08LogY ^ 2) = (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogY) := pow_two q11EdgeS004G008082P08LogY
  have hBridge38 : (q11EdgeS004G008082P08LogY ^ 2) = N3.frac (101187586517223162421921) (6335909297821627489886881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6335909297821627489886881 - (101187586517223162421921 : Int) * 1) * (6335909297821627489886881 : Int) = (6234721711304404327464960 : Int) * 1 * 6335909297821627489886881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2)) = N3.frac (6234721711304404327464960) (6335909297821627489886881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (162838909162426095704787683926003923223117058163088938882668407345497460349732697301448213152328978082999454778753924758741148999577574783743154154864414845695121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6335909297821627489886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (160238291723835497883628069588471636453763438905218904182878198048987676037819386111467419487074020735210319864148047866540975542504131167749762002083414131343360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6234721711304404327464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * 6335909297821627489886881 * (160238291723835497883628069588471636453763438905218904182878198048987676037819386111467419487074020735210319864148047866540975542504131167749762002083414131343360 : Int) = (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * 162838909162426095704787683926003923223117058163088938882668407345497460349732697301448213152328978082999454778753924758741148999577574783743154154864414845695121 * (6234721711304404327464960 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))) = N3.frac (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369) (160238291723835497883628069588471636453763438905218904182878198048987676037819386111467419487074020735210319864148047866540975542504131167749762002083414131343360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (160238291723835497883628069588471636453763438905218904182878198048987676037819386111467419487074020735210319864148047866540975542504131167749762002083414131343360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * (80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 : Int) = (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * 1 * 160238291723835497883628069588471636453763438905218904182878198048987676037819386111467419487074020735210319864148047866540975542504131167749762002083414131343360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2)))) = N3.frac (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369) (80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G008082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G008082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G008082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G008082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((708805795433 : Int) * 1099511627776 - (1417611590865 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G008082P08LogUp - q11EdgeS004G008082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1417611590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1417611590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1417611590865 : Int) = (1 : Int) * 1099511627776 * (1417611590865 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G008082P08LogUp - q11EdgeS004G008082P08LogDown) / q11EdgeS004G008082P08LogDown) = N3.frac (1) (1417611590865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22629227809777117430959287611713365143731504014580885187260144140110435080979107555002871659300730973630647751314609447156875486157608166744 : Int) * 80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 - (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * 89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065) * (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) = (1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923 : Int) * 89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 * 80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) = N3.frac (1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923) (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G008082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923 : Int) * 1 + (0 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) * (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) = (1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogK : Rat) * L2.lo)) = N3.frac (1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923) (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22629227809777117430959287611713365143731504014580885187260144140110435080979107555002871659300730973630647751314609447156875486157608166744 : Int) * 80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 + (341449941995104461055042430086553374449803082475162037100904874636735063810326459423679082915664880837989296128837625934881507940051328091974191412369 : Int) * 89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065) * (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) = (1567632643755967278759011790655102211572612590230592597884974298239521642731453847985271962188758544481796368485181667585109073296445777882121622651473708233166749 : Int) * 89053803286262127934328870857382282475692265478567089648512867302542465883927707736453129013628359322600212350582338666357225749226628387065 * 80119145861917748941814034794235818226881719452609452091439099024493838018909693055733709743537010367605159932074023933270487771252065583874881001041707065671680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) = N3.frac (1567632643755967278759011790655102211572612590230592597884974298239521642731453847985271962188758544481796368485181667585109073296445777882121622651473708233166749) (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1417611590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1567632643755967278759011790655102211572612590230592597884974298239521642731453847985271962188758544481796368485181667585109073296445777882121622651473708233166749 : Int) * 1417611590865 + (1 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) * (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) = (1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 * 1417611590865 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogUp - q11EdgeS004G008082P08LogDown) / q11EdgeS004G008082P08LogDown)) = N3.frac (1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413) (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G008082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413 : Int) * 1 + (0 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) * (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Int) = (1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogUp - q11EdgeS004G008082P08LogDown) / q11EdgeS004G008082P08LogDown)) + ((q11EdgeS004G008082P08LogK : Rat) * L2.hi)) = N3.frac (1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413) (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (279394008856 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 ≤ (1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157111050103577692260783519327620065076812403152887425099514834692702747099806247015533521736740506610084148053810926530392332169387179640675047636400803925721088 rfl
  have hInt114 : (1567632643703383987691765703652625677339283370565322923183799344525982292037396648158481687437511965712783976836131315981268078902474025659353718125309682755661923 : Int) * 1099511627776 < ((279394008856 : Int)+1) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6012063181264088976258897159828537938393079994698040385941295790193322780356240118275962128515609291695513166715888916331435226217021870317690789443810640130998271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogK : Rat) * L2.lo))) = N3.frac (279394008856) 1099511627776 := root129_rdn_cert (279394008856 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((279394008867 : Int)-1) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 < (1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066172786155829741611144947934368875513253350342237883964725256201238108597950372476026567469124274385630016581363525525192039893911650786999116390245570055241727 rfl
  have hInt118 : (1567632643760319087301719424894377567004902033881754848639142850789719833950364939226489842215852587517107615180590929104507830912826370693314141378184201012416413 : Int) * 1099511627776 ≤ (279394008867 : Int) * 6169174231367666668519680679156158003469892397850927811040810624886025527456046365291495650252349798305597314769699842861827558386409049958365837080211444056719360 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5103001445211836926908535731221789127956639047508689927076085368684787418858095992815469082783225523919967298188336317336635518492497399171366720689965874001477632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogUp - q11EdgeS004G008082P08LogDown) / q11EdgeS004G008082P08LogDown)) + ((q11EdgeS004G008082P08LogK : Rat) * L2.hi))) = N3.frac (279394008867) 1099511627776 := root129_rup_cert (279394008867 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G008082P08LogPositive.lo = N3.frac (34924251107) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G008082P08LogPositive.hi = N3.frac (279394008867) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (279394008856 : Int) * 137438953472 = (34924251107 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogK : Rat) * L2.lo))) = q11EdgeS004G008082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (279394008867 : Int) * 1099511627776 = (279394008867 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P08LogY * q11EdgeS004G008082P08LogP6) / ((1 : Rat) - (q11EdgeS004G008082P08LogY ^ 2))))) + ((q11EdgeS004G008082P08LogUp - q11EdgeS004G008082P08LogDown) / q11EdgeS004G008082P08LogDown)) + ((q11EdgeS004G008082P08LogK : Rat) * L2.hi))) = q11EdgeS004G008082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G008082P08LogValue : QI := ⟨((34924251107 : Rat) / 137438953472), ((279394008867 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082P08LogValue_exact : logI q11EdgeS004G008082P08LogArgument = q11EdgeS004G008082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P08LogArgument q11EdgeS004G008082P08LogK q11EdgeS004G008082P08LogPositive q11EdgeS004G008082P08LogValue q11EdgeS004G008082P08LogK_exact q11EdgeS004G008082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P08LogArgument = N3.frac (9419409868222064783684362818191560338641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (9419409868222064783684362818191560338641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9419409868222064783684362818191560338640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P08LogPositive.lo = N3.frac (34924251107) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G008082P08LogPositive.hi = N3.frac (279394008867) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G008082P08LogValue.lo = N3.frac (34924251107) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G008082P08LogValue.hi = N3.frac (279394008867) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34924251107 : Int) * 137438953472 = (34924251107 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G008082P08LogPositive.lo = q11EdgeS004G008082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (279394008867 : Int) * 1099511627776 = (279394008867 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G008082P08LogPositive.hi = q11EdgeS004G008082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P08AtanMagnitude : Rat := ((80053926987524477879 : Rat) / 54870562618750000000)
def q11EdgeS004G008082P08AtanReduced : Rat := ((54870562618750000000 : Rat) / 80053926987524477879)
def q11EdgeS004G008082P08AtanRatio : Rat := ((-20679530487573433637 : Rat) / 484827395806347911516)
def q11EdgeS004G008082P08AtanDown : Rat := ((-46897894849 : Rat) / 1099511627776)
def q11EdgeS004G008082P08AtanUp : Rat := ((-732779607 : Rat) / 17179869184)
def q11EdgeS004G008082P08AtanIndex : Nat := 3
theorem q11EdgeS004G008082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P08AtanArgument = q11EdgeS004G008082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P08AtanArgument = N3.frac (80053926987524477879) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (80053926987524477879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80053926987524477879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P08AtanMagnitude = N3.frac (80053926987524477879) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80053926987524477879 : Int) * 54870562618750000000 = (80053926987524477879 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082P08AtanArgument = q11EdgeS004G008082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P08AtanMagnitude = q11EdgeS004G008082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P08AtanMagnitude = N3.frac (80053926987524477879) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (80053926987524477879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25183364368774477878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (80053926987524477879 : Int) = (54870562618750000000 : Int) * 1 * (80053926987524477879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P08AtanMagnitude) = N3.frac (54870562618750000000) (80053926987524477879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P08AtanReduced = N3.frac (54870562618750000000) (80053926987524477879) := rfl
  have hInt14 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 80053926987524477879 = (54870562618750000000 : Int) * 80053926987524477879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P08AtanMagnitude) = q11EdgeS004G008082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P08AtanIndex_exact : atIdx q11EdgeS004G008082P08AtanReduced = q11EdgeS004G008082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P08AtanReduced = N3.frac (54870562618750000000) (80053926987524477879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (80053926987524477879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80053926987524477878 rfl
  have hInt12 : (1 : Int) * 80053926987524477879 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358910573962475522121 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (80053926987524477879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80053926987524477878 rfl
  have hInt24 : (3 : Int) * 80053926987524477879 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198802719987426566363 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (80053926987524477879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80053926987524477878 rfl
  have hInt36 : (5 : Int) * 80053926987524477879 ≤ (54870562618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38694866012377610605 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G008082P08AtanIndex]
theorem q11EdgeS004G008082P08AtanRatio_exact : (q11EdgeS004G008082P08AtanReduced - (q11EdgeS004G008082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P08AtanReduced * ((q11EdgeS004G008082P08AtanIndex : Rat) / 4)) = q11EdgeS004G008082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P08AtanReduced = N3.frac (54870562618750000000) (80053926987524477879) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G008082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G008082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320215707950097911516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 4 - (3 : Int) * 80053926987524477879) * (320215707950097911516 : Int) = (-20679530487573433637 : Int) * 80053926987524477879 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082P08AtanReduced - ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20679530487573433637) (320215707950097911516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (3 : Int) * (80053926987524477879 : Int) = (41152921964062500000 : Int) * 80053926987524477879 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082P08AtanReduced * ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (41152921964062500000) (80053926987524477879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 80053926987524477879 + (41152921964062500000 : Int) * 1) * (80053926987524477879 : Int) = (121206848951586977879 : Int) * 1 * 80053926987524477879 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P08AtanReduced * ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (121206848951586977879) (80053926987524477879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (320215707950097911516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80053926987524477879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (484827395806347911516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121206848951586977879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20679530487573433637 : Int) * 80053926987524477879 * (484827395806347911516 : Int) = (-20679530487573433637 : Int) * 320215707950097911516 * (121206848951586977879 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P08AtanReduced - ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P08AtanReduced * ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20679530487573433637) (484827395806347911516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P08AtanRatio = N3.frac (-20679530487573433637) (484827395806347911516) := rfl
  have hInt35 : (484827395806347911516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (484827395806347911516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20679530487573433637 : Int) * 484827395806347911516 = (-20679530487573433637 : Int) * 484827395806347911516 := rfl
  have hBridge38 : ((q11EdgeS004G008082P08AtanReduced - ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P08AtanReduced * ((q11EdgeS004G008082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P08AtanDown_exact : rdn q11EdgeS004G008082P08AtanRatio = q11EdgeS004G008082P08AtanDown := by
  have hBridge1 : q11EdgeS004G008082P08AtanRatio = N3.frac (-20679530487573433637) (484827395806347911516) := rfl
  have hInt2 : 0 < (484827395806347911516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46897894849 : Int) * 484827395806347911516 ≤ (-20679530487573433637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405322962436742279772 rfl
  have hInt4 : (-20679530487573433637 : Int) * 1099511627776 < ((-46897894849 : Int)+1) * 484827395806347911516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79504433369605631743 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P08AtanRatio) = N3.frac (-46897894849) 1099511627776 := root129_rdn_cert (-46897894849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46897894849 : Int) * 1099511627776 = (-46897894849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P08AtanRatio) = q11EdgeS004G008082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P08AtanUp_exact : rup q11EdgeS004G008082P08AtanRatio = q11EdgeS004G008082P08AtanUp := by
  have hBridge1 : q11EdgeS004G008082P08AtanRatio = N3.frac (-20679530487573433637) (484827395806347911516) := rfl
  have hInt2 : 0 < (484827395806347911516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46897894848 : Int)-1) * 484827395806347911516 < (-20679530487573433637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405322962436742279771 rfl
  have hInt4 : (-20679530487573433637 : Int) * 1099511627776 ≤ (-46897894848 : Int) * 484827395806347911516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79504433369605631744 rfl
  have hBridge5 : (rup q11EdgeS004G008082P08AtanRatio) = N3.frac (-46897894848) 1099511627776 := root129_rup_cert (-46897894848 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P08AtanUp = N3.frac (-732779607) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46897894848 : Int) * 17179869184 = (-732779607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P08AtanRatio) = q11EdgeS004G008082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P08AtanH0 : Rat := ((8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G008082P08AtanH1 : Rat := ((2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G008082P08AtanH2 : Rat := ((1222836113759487347059163639347520629036071528891533456595609135224718433093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G008082P08AtanH3 : Rat := ((144484229504035103535024821814481429809220535126335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082P08AtanH4 : Rat := ((13278389302889510175172727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P08AtanP1 : Rat := ((2199412541267860732801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082P08AtanP2 : Rat := ((4837415526686349190999688286858688717305601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082P08AtanP3 : Rat := ((10639472376717830252031059610792355477937687227093570014121718401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082P08AtanP4 : Rat := ((23400588977826169142069938372007051731065552290374388358385275917007710350301225971201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082P08AtanP5 : Rat := ((51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082P08AtanP6 : Rat := ((113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082P08AtanH6_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 6 0 = q11EdgeS004G008082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P08AtanH5_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 5 1 = q11EdgeS004G008082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2199412541267860732801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH6)) = q11EdgeS004G008082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P08AtanDown ^ 2) 5 0 q11EdgeS004G008082P08AtanH6 q11EdgeS004G008082P08AtanH5 q11EdgeS004G008082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff47cfff7a31be56 : q11EdgeS004G008082P08AtanH4 = N3.frac (13278389302889510175172727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanH4_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 4 2 = q11EdgeS004G008082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH4 = N3.frac (13278389302889510175172727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff47cfff7a31be56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2199412541267860732801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2199412541267860732801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH5) = N3.frac (-2199412541267860732801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2199412541267860732801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278389302889510175172727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH5)) = N3.frac (13278389302889510175172727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278389302889510175172727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278389302889510175172727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH5)) = q11EdgeS004G008082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P08AtanDown ^ 2) 4 1 q11EdgeS004G008082P08AtanH5 q11EdgeS004G008082P08AtanH4 q11EdgeS004G008082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b456b61d7b85275 : q11EdgeS004G008082P08AtanH3 = N3.frac (144484229504035103535024821814481429809220535126335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanH3_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 3 3 = q11EdgeS004G008082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH3 = N3.frac (144484229504035103535024821814481429809220535126335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b456b61d7b85275
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P08AtanH4 = N3.frac (13278389302889510175172727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff47cfff7a31be56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2199412541267860732801 : Int) * (13278389302889510175172727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29204655960612195305710946347227019530969518327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH4) = N3.frac (-29204655960612195305710946347227019530969518327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29204655960612195305710946347227019530969518327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144484229504035103535024821814481429809220535126335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH4)) = N3.frac (144484229504035103535024821814481429809220535126335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144484229504035103535024821814481429809220535126335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144484229504035103535024821814481429809220535126335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH4)) = q11EdgeS004G008082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P08AtanDown ^ 2) 3 2 q11EdgeS004G008082P08AtanH4 q11EdgeS004G008082P08AtanH3 q11EdgeS004G008082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53dd353308606587 : q11EdgeS004G008082P08AtanH2 = N3.frac (1222836113759487347059163639347520629036071528891533456595609135224718433093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanH2_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 2 4 = q11EdgeS004G008082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH2 = N3.frac (1222836113759487347059163639347520629036071528891533456595609135224718433093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53dd353308606587
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P08AtanH3 = N3.frac (144484229504035103535024821814481429809220535126335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b456b61d7b85275
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2199412541267860732801 : Int) * (144484229504035103535024821814481429809220535126335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-317780426386598668412305733464380486474962328654096276532792454213414335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH3) = N3.frac (-317780426386598668412305733464380486474962328654096276532792454213414335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-317780426386598668412305733464380486474962328654096276532792454213414335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222836113759487347059163639347520629036071528891533456595609135224718433093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH3)) = N3.frac (1222836113759487347059163639347520629036071528891533456595609135224718433093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222836113759487347059163639347520629036071528891533456595609135224718433093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222836113759487347059163639347520629036071528891533456595609135224718433093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH3)) = q11EdgeS004G008082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P08AtanDown ^ 2) 2 3 q11EdgeS004G008082P08AtanH3 q11EdgeS004G008082P08AtanH2 q11EdgeS004G008082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0157547cb9c47035 : q11EdgeS004G008082P08AtanH1 = N3.frac (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanH1_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 1 5 = q11EdgeS004G008082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH1 = N3.frac (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0157547cb9c47035
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P08AtanH2 = N3.frac (1222836113759487347059163639347520629036071528891533456595609135224718433093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53dd353308606587
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2199412541267860732801 : Int) * (1222836113759487347059163639347520629036071528891533456595609135224718433093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2689521084517868906379887257201492913495945415213149111148600492475718964618876600610183468983493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH2) = N3.frac (-2689521084517868906379887257201492913495945415213149111148600492475718964618876600610183468983493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2689521084517868906379887257201492913495945415213149111148600492475718964618876600610183468983493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH2)) = N3.frac (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH2)) = q11EdgeS004G008082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P08AtanDown ^ 2) 1 4 q11EdgeS004G008082P08AtanH2 q11EdgeS004G008082P08AtanH1 q11EdgeS004G008082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_176fa0f7e30d9adb : q11EdgeS004G008082P08AtanH0 = N3.frac (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanH0_exact : hsum (-q11EdgeS004G008082P08AtanDown ^ 2) 0 6 = q11EdgeS004G008082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge8 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (-2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P08AtanH0 = N3.frac (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_176fa0f7e30d9adb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P08AtanH1 = N3.frac (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0157547cb9c47035
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2199412541267860732801 : Int) * (2464375505404133276259870183368631199452627777906720800177684456542188064312020958675911026942761787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5420178392979173429815761931366174889906233665934696922771536733418161573765111367045215117162299229846535393948600275387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH1) = N3.frac (-5420178392979173429815761931366174889906233665934696922771536733418161573765111367045215117162299229846535393948600275387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5420178392979173429815761931366174889906233665934696922771536733418161573765111367045215117162299229846535393948600275387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH1)) = N3.frac (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P08AtanDown ^ 2)) * q11EdgeS004G008082P08AtanH1)) = q11EdgeS004G008082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P08AtanDown ^ 2) 0 5 q11EdgeS004G008082P08AtanH1 q11EdgeS004G008082P08AtanH0 q11EdgeS004G008082P08AtanH1_exact hBridge33
theorem q11EdgeS004G008082P08AtanP0_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c9eb10278e5dfea : q11EdgeS004G008082P08AtanP1 = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanP1_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP1 = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c9eb10278e5dfea
  have hBridge2 : q11EdgeS004G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge10 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2199412541267860732801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08AtanP0 * (q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2199412541267860732801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2199412541267860732801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P08AtanP0 * (q11EdgeS004G008082P08AtanDown ^ 2)) = q11EdgeS004G008082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08AtanDown ^ 2) 0 q11EdgeS004G008082P08AtanP0 q11EdgeS004G008082P08AtanP1 q11EdgeS004G008082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_530b9564d3765413 : q11EdgeS004G008082P08AtanP2 = N3.frac (4837415526686349190999688286858688717305601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanP2_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP2 = N3.frac (4837415526686349190999688286858688717305601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_530b9564d3765413
  have hBridge2 : q11EdgeS004G008082P08AtanP1 = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c9eb10278e5dfea
  have hBridge3 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge10 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2199412541267860732801 : Int) * (2199412541267860732801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4837415526686349190999688286858688717305601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08AtanP1 * (q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (4837415526686349190999688286858688717305601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4837415526686349190999688286858688717305601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4837415526686349190999688286858688717305601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P08AtanP1 * (q11EdgeS004G008082P08AtanDown ^ 2)) = q11EdgeS004G008082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08AtanDown ^ 2) 1 q11EdgeS004G008082P08AtanP1 q11EdgeS004G008082P08AtanP2 q11EdgeS004G008082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36289582b18543bb : q11EdgeS004G008082P08AtanP3 = N3.frac (10639472376717830252031059610792355477937687227093570014121718401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanP3_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP3 = N3.frac (10639472376717830252031059610792355477937687227093570014121718401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36289582b18543bb
  have hBridge2 : q11EdgeS004G008082P08AtanP2 = N3.frac (4837415526686349190999688286858688717305601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_530b9564d3765413
  have hBridge3 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge10 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4837415526686349190999688286858688717305601 : Int) * (2199412541267860732801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10639472376717830252031059610792355477937687227093570014121718401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08AtanP2 * (q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (10639472376717830252031059610792355477937687227093570014121718401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10639472376717830252031059610792355477937687227093570014121718401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10639472376717830252031059610792355477937687227093570014121718401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P08AtanP2 * (q11EdgeS004G008082P08AtanDown ^ 2)) = q11EdgeS004G008082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08AtanDown ^ 2) 2 q11EdgeS004G008082P08AtanP2 q11EdgeS004G008082P08AtanP3 q11EdgeS004G008082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9792b87ea58eb3ad : q11EdgeS004G008082P08AtanP4 = N3.frac (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanP4_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP4 = N3.frac (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9792b87ea58eb3ad
  have hBridge2 : q11EdgeS004G008082P08AtanP3 = N3.frac (10639472376717830252031059610792355477937687227093570014121718401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36289582b18543bb
  have hBridge3 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge10 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10639472376717830252031059610792355477937687227093570014121718401 : Int) * (2199412541267860732801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08AtanP3 * (q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P08AtanP3 * (q11EdgeS004G008082P08AtanDown ^ 2)) = q11EdgeS004G008082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08AtanDown ^ 2) 3 q11EdgeS004G008082P08AtanP3 q11EdgeS004G008082P08AtanP4 q11EdgeS004G008082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aafb349b0a05a1e9 : q11EdgeS004G008082P08AtanP5 = N3.frac (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanP5_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP5 = N3.frac (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aafb349b0a05a1e9
  have hBridge2 : q11EdgeS004G008082P08AtanP4 = N3.frac (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9792b87ea58eb3ad
  have hBridge3 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge10 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23400588977826169142069938372007051731065552290374388358385275917007710350301225971201 : Int) * (2199412541267860732801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08AtanP4 * (q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P08AtanP4 * (q11EdgeS004G008082P08AtanDown ^ 2)) = q11EdgeS004G008082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08AtanDown ^ 2) 4 q11EdgeS004G008082P08AtanP4 q11EdgeS004G008082P08AtanP5 q11EdgeS004G008082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_479ec0724f21fbc6 : q11EdgeS004G008082P08AtanP6 = N3.frac (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanP6_exact : (q11EdgeS004G008082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P08AtanP6 = N3.frac (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_479ec0724f21fbc6
  have hBridge2 : q11EdgeS004G008082P08AtanP5 = N3.frac (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aafb349b0a05a1e9
  have hBridge3 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46897894849 : Int) * (-46897894849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2199412541267860732801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P08AtanDown ^ 2) = (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanDown) := pow_two q11EdgeS004G008082P08AtanDown
  have hBridge10 : (q11EdgeS004G008082P08AtanDown ^ 2) = N3.frac (2199412541267860732801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51467548870885346240631354360878860088060052822363437753704445965931276758366282082333223031475592782064001 : Int) * (2199412541267860732801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P08AtanP5 * (q11EdgeS004G008082P08AtanDown ^ 2)) = N3.frac (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P08AtanP5 * (q11EdgeS004G008082P08AtanDown ^ 2)) = q11EdgeS004G008082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P08AtanDown ^ 2) 5 q11EdgeS004G008082P08AtanP5 q11EdgeS004G008082P08AtanP6 q11EdgeS004G008082P08AtanP5_exact hBridge19
def q11EdgeS004G008082P08AtanSeries : QI := ⟨((-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517 : Rat) / (3465 * 2 ^ 520)), ((-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G008082P08AtanShifted : QI := ⟨((681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643 : Rat) / (330448150634765625 * 2 ^ 520)), ((681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G008082P08AtanPositive : QI := ⟨((1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643 : Rat) / (330448150634765625 * 2 ^ 520)), ((1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G008082P08AtanValue : QI := ⟨((1066441359801 : Rat) / 1099511627776), ((1066441359803 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7a9ee54d9a79e073 : q11EdgeS004G008082P08AtanSeries.lo = N3.frac (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6f713cc57ca4ffe : q11EdgeS004G008082P08AtanSeries.hi = N3.frac (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanSeries_exact : atser q11EdgeS004G008082P08AtanRatio = q11EdgeS004G008082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P08AtanRatio q11EdgeS004G008082P08AtanDown q11EdgeS004G008082P08AtanUp q11EdgeS004G008082P08AtanH0 q11EdgeS004G008082P08AtanP6 q11EdgeS004G008082P08AtanSeries
    q11EdgeS004G008082P08AtanDown_exact q11EdgeS004G008082P08AtanUp_exact q11EdgeS004G008082P08AtanH0_exact q11EdgeS004G008082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P08AtanDown = N3.frac (-46897894849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P08AtanUp = N3.frac (-732779607) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G008082P08AtanH0 = N3.frac (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_176fa0f7e30d9adb
  have hBridge7 : q11EdgeS004G008082P08AtanP6 = N3.frac (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_479ec0724f21fbc6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46897894849 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46897894848 rfl
  have hBridge11 : q11EdgeS004G008082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-46897894849 : Int) * (8942075649178159089727944169059069969662524338487324775035463133679925848714589628024675933998515286695557955491621464272453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-419364523526960718257454681657474942706966686442281841018925730289337192875133906187287275529963234037567365672031485531960911081294597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanH0) = N3.frac (-419364523526960718257454681657474942706966686442281841018925730289337192875133906187287275529963234037567365672031485531960911081294597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082P08AtanDown) = N3.frac (46897894849) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46897894849) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46897894849 : Int) * (113198372454941755650798433516800129719465763008205907394863466382382931095298687556328817402521109837359866634986070597141996801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5308765368469796446930596497964809758533065222014394569144938369112641128559730247264413643011956316655282517220240203444456005895192378049 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) = N3.frac (5308765368469796446930596497964809758533065222014394569144938369112641128559730247264413643011956316655282517220240203444456005895192378049) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5308765368469796446930596497964809758533065222014394569144938369112641128559730247264413643011956316655282517220240203444456005895192378049 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (408366566805368957456199730612677673733312709385722659164995259162510856043056172866493357154765870511944809016941554111112000453476336773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) / (13 : Rat)) = N3.frac (408366566805368957456199730612677673733312709385722659164995259162510856043056172866493357154765870511944809016941554111112000453476336773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-419364523526960718257454681657474942706966686442281841018925730289337192875133906187287275529963234037567365672031485531960911081294597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (408366566805368957456199730612677673733312709385722659164995259162510856043056172866493357154765870511944809016941554111112000453476336773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanH0) - (((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) / (13 : Rat))) = N3.frac (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-419364523526960718257454681657474942706966686442281841018925730289337192875133906187287275529963234037567365672031485531960911081294597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (408366566805368957456199730612677673733312709385722659164995259162510856043056172866493357154765870511944809016941554111112000453476336773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-506980600322129424481656094656744837504008804075852915071275638354407520195486645651160540184226251561760815642995439408693570736552352968698434777221664412627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanH0) + (((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) / (13 : Rat))) = N3.frac (-506980600322129424481656094656744837504008804075852915071275638354407520195486645651160540184226251561760815642995439408693570736552352968698434777221664412627) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-732779607 : Int) * 1099511627776 - (-46897894849 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G008082P08AtanUp - q11EdgeS004G008082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-506980600322129424481656094656744837504008804075852915071275638354407520195486645651160540184226251561760815642995439408693570736552352968698434777221664412627 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanH0) + (((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P08AtanUp - q11EdgeS004G008082P08AtanDown)) = N3.frac (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082P08AtanSeries.lo = N3.frac (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a9ee54d9a79e073
  have hBridge53 : q11EdgeS004G008082P08AtanSeries.hi = N3.frac (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f713cc57ca4ffe
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanH0) - (((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) / (13 : Rat))) = q11EdgeS004G008082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082P08AtanDown * q11EdgeS004G008082P08AtanH0) + (((-q11EdgeS004G008082P08AtanDown) * q11EdgeS004G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P08AtanUp - q11EdgeS004G008082P08AtanDown)) = q11EdgeS004G008082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_68a6cd1f1ee07237 : q11EdgeS004G008082P08AtanShifted.lo = N3.frac (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56dabc4225550b08 : q11EdgeS004G008082P08AtanShifted.hi = N3.frac (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanShifted_exact : atanS q11EdgeS004G008082P08AtanReduced = q11EdgeS004G008082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P08AtanReduced q11EdgeS004G008082P08AtanRatio q11EdgeS004G008082P08AtanIndex q11EdgeS004G008082P08AtanSeries q11EdgeS004G008082P08AtanShifted
    q11EdgeS004G008082P08AtanIndex_exact q11EdgeS004G008082P08AtanRatio_exact q11EdgeS004G008082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P08AtanSeries.lo = N3.frac (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a9ee54d9a79e073
  have hBridge9 : q11EdgeS004G008082P08AtanSeries.hi = N3.frac (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f713cc57ca4ffe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-506980600322129427311636402617951712675472937221709194043132714397465548208903791647360772562605529526559780725522922056471097223957322958704597919812678249517 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G008082P08AtanSeries.lo) = N3.frac (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-506980600311312565754811181575007603102775482826434022506941513316680541330384732576150052310509390914645815962926639092357896788219625732969700868635368952787 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G008082P08AtanSeries.hi) = N3.frac (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P08AtanShifted.lo = N3.frac (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68a6cd1f1ee07237
  have hBridge21 : q11EdgeS004G008082P08AtanShifted.hi = N3.frac (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dabc4225550b08
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G008082P08AtanSeries.lo) = q11EdgeS004G008082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G008082P08AtanSeries.hi) = q11EdgeS004G008082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c146abf8185d3359 : q11EdgeS004G008082P08AtanPositive.lo = N3.frac (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17cdf707d885ec34 : q11EdgeS004G008082P08AtanPositive.hi = N3.frac (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P08AtanPositive_exact : atanP q11EdgeS004G008082P08AtanMagnitude = q11EdgeS004G008082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P08AtanMagnitude q11EdgeS004G008082P08AtanReduced q11EdgeS004G008082P08AtanShifted q11EdgeS004G008082P08AtanPositive
    q11EdgeS004G008082P08AtanReduced_exact q11EdgeS004G008082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P08AtanMagnitude = N3.frac (80053926987524477879) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (80053926987524477879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25183364368774477878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P08AtanShifted.lo = N3.frac (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68a6cd1f1ee07237
  have hBridge24 : q11EdgeS004G008082P08AtanShifted.hi = N3.frac (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dabc4225550b08
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (681528725549898132730098975009169170734971233202785725076095586554494710400776619741374561366092537884261382387656310631659568855613788364938411102030008101970477534734635677 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P08AtanShifted.hi) = N3.frac (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (681528725548866556423878111381819279939844928811908603600388484948289410689521072502619366338041869385057099689974668768732001726934184996915090818580184876745478631077260643 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P08AtanShifted.lo) = N3.frac (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P08AtanPositive.lo = N3.frac (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c146abf8185d3359
  have hBridge46 : q11EdgeS004G008082P08AtanPositive.hi = N3.frac (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17cdf707d885ec34
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P08AtanShifted.hi) = q11EdgeS004G008082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P08AtanShifted.lo) = q11EdgeS004G008082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P08AtanValue_exact : atanI q11EdgeS004G008082P08AtanArgument = q11EdgeS004G008082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P08AtanArgument q11EdgeS004G008082P08AtanMagnitude q11EdgeS004G008082P08AtanPositive q11EdgeS004G008082P08AtanValue
    q11EdgeS004G008082P08AtanMagnitude_exact q11EdgeS004G008082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P08AtanArgument = N3.frac (80053926987524477879) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (80053926987524477879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80053926987524477879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P08AtanPositive.lo = N3.frac (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c146abf8185d3359
  have hBridge10 : q11EdgeS004G008082P08AtanPositive.hi = N3.frac (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17cdf707d885ec34
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1066441359801 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 977650576246722792695769306920302591170641821126338406073214335779762694958177394119506943340602180053427882244411979072571591120561148261259597287341007149462973017613139968 rfl
  have hInt13 : (1100115349716293938806283227134323018259600521715054779376810746266475839921123507382364357687744950691636834996793927399896524641288680512531109819401910678297593213891980643 : Int) * 1099511627776 < ((1066441359801 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156579269389290365263800923030460515072424647827583543482746123265547665496042339147546143650323610399354353805787585532122188272588140431718737522377776850537026982386860031 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P08AtanPositive.lo) = N3.frac (1066441359801) 1099511627776 := root129_rdn_cert (1066441359801 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1066441359803 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 977650880474259355853059564790107724908906206717819190125523558172629091337351144931468546376934610219052920343757199043958925113551388705309209033176833598277913541473206271 rfl
  have hInt17 : (1100115349717325515118175239989852974844524677255685716383733180217450749380158856916346104518066717857176383129430198215088002950219281703577898999817480346987483791597949597 : Int) * 1099511627776 ≤ (1066441359803 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 156578965161753802106510665160655381334160262236102759430436900872681269116868588335584540613991180233729315706442365560734854279597899987669125776541950401722086458526793728 rfl
  have hBridge18 : (rup q11EdgeS004G008082P08AtanPositive.hi) = N3.frac (1066441359803) 1099511627776 := root129_rup_cert (1066441359803 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P08AtanValue.lo = N3.frac (1066441359801) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082P08AtanValue.hi = N3.frac (1066441359803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066441359801 : Int) * 1099511627776 = (1066441359801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P08AtanPositive.lo) = q11EdgeS004G008082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1066441359803 : Int) * 1099511627776 = (1066441359803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P08AtanPositive.hi) = q11EdgeS004G008082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P08 : EV := ⟨⟨((-107171362901 : Rat) / 549755813888), ((-107171362897 : Rat) / 549755813888)⟩, ⟨((34924251107 : Rat) / 274877906944), ((279394008867 : Rat) / 2199023255552)⟩, ⟨((1066441359801 : Rat) / 1099511627776), ((1066441359803 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082P08AtU_exact : edge q11EdgeS004G008082P08U q11EdgeS004G008082Y = q11EdgeS004G008082P08 := by
  refine q11Edge082_exact q11EdgeS004G008082P08U q11EdgeS004G008082Y q11EdgeS004G008082P08LogArgument q11EdgeS004G008082P08AtanArgument q11EdgeS004G008082P08LogValue q11EdgeS004G008082P08AtanValue q11EdgeS004G008082P08
    q11EdgeS004G008082P08LogArgument_exact q11EdgeS004G008082P08AtanArgument_exact q11EdgeS004G008082P08LogValue_exact q11EdgeS004G008082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P08U = N3.frac (80053926987524477879) (85473823748375605000) := rfl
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
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (80053926987524477879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80053926987524477879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P08LogValue.lo = N3.frac (34924251107) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G008082P08LogValue.hi = N3.frac (279394008867) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (34924251107 : Int) * (274877906944 : Int) = (34924251107 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) = N3.frac (34924251107) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (279394008867 : Int) * (2199023255552 : Int) = (279394008867 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) = N3.frac (279394008867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P08AtanValue.lo = N3.frac (1066441359801) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082P08AtanValue.hi = N3.frac (1066441359803) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((34924251107 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-239953655837 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) - (1 : Rat)) = N3.frac (-239953655837) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80053926987524477879 : Int) * (-239953655837 : Int) * (23494865770453846822349701120000 : Int) = (-19209232444764774757590685729723 : Int) * 85473823748375605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) - (1 : Rat))) = N3.frac (-19209232444764774757590685729723) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1066441359801 : Int) * (1174743288522692341117485056 : Int) = (731452967652320869235859375 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.lo) = N3.frac (731452967652320869235859375) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19209232444764774757590685729723 : Int) * 1174743288522692341117485056 + (731452967652320869235859375 : Int) * 23494865770453846822349701120000) * (23494865770453846822349701120000 : Int) = (-4580173091718357372873498229723 : Int) * 23494865770453846822349701120000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.lo)) = N3.frac (-4580173091718357372873498229723) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((279394008867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1919629246685 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1919629246685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (37591785232726154915759521792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (80053926987524477879 : Int) * (-1919629246685 : Int) * (37591785232726154915759521792000 : Int) = (-30734771911447520972772543316223 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) - (1 : Rat))) = N3.frac (-30734771911447520972772543316223) (37591785232726154915759521792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1066441359803 : Int) * (1174743288522692341117485056 : Int) = (731452967653692633301328125 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.hi) = N3.frac (731452967653692633301328125) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (37591785232726154915759521792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (37591785232726154915759521792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-30734771911447520972772543316223 : Int) * 1174743288522692341117485056 + (731452967653692633301328125 : Int) * 37591785232726154915759521792000) * (37591785232726154915759521792000 : Int) = (-7328276946529356707130043316223 : Int) * 37591785232726154915759521792000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.hi)) = N3.frac (-7328276946529356707130043316223) (37591785232726154915759521792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23494865770453846822349701120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-214342725802 : Int) * 23494865770453846822349701120000 ≤ (-4580173091718357372873498229723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20098702549979967426622182653952 rfl
  have hInt80 : (-4580173091718357372873498229723 : Int) * 1099511627776 < ((-214342725802 : Int)+1) * 23494865770453846822349701120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3396163220473879395727518466047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.lo))) = N3.frac (-214342725802) 1099511627776 := root129_rdn_cert (-214342725802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (37591785232726154915759521792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-214342725794 : Int)-1) * 37591785232726154915759521792000 < (-7328276946529356707130043316223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10924576606637271689243186429951 rfl
  have hInt84 : (-7328276946529356707130043316223 : Int) * 1099511627776 ≤ (-214342725794 : Int) * 37591785232726154915759521792000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26667208626088883226516335362048 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.hi))) = N3.frac (-214342725794) 1099511627776 := root129_rup_cert (-214342725794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P08.g.lo = N3.frac (-107171362901) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-214342725802 : Int) * 549755813888 = (-107171362901 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.lo))) = q11EdgeS004G008082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P08.g.hi = N3.frac (-107171362897) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-214342725794 : Int) * 549755813888 = (-107171362897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P08AtanValue.hi))) = q11EdgeS004G008082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P08.l.lo = N3.frac (34924251107) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34924251107 : Int) * 274877906944 = (34924251107 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.lo) = q11EdgeS004G008082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P08.l.hi = N3.frac (279394008867) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (279394008867 : Int) * 2199023255552 = (279394008867 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P08LogValue.hi) = q11EdgeS004G008082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P08.a.lo = N3.frac (1066441359801) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1066441359801 : Int) * 1099511627776 = (1066441359801 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082P08AtanValue.lo = q11EdgeS004G008082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P08.a.hi = N3.frac (1066441359803) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1066441359803 : Int) * 1099511627776 = (1066441359803 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082P08AtanValue.hi = q11EdgeS004G008082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P08_exact : edge (q11EdgeS004G008082X - pinnedEdge 8) q11EdgeS004G008082Y = q11EdgeS004G008082P08 := by
  rw [q11EdgeS004G008082P08U_exact]
  exact q11EdgeS004G008082P08AtU_exact

end Li2Lean.P0.Q11Data
end
