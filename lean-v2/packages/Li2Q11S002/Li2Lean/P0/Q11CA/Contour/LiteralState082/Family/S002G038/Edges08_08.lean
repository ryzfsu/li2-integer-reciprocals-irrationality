/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082P08U : Rat := ((1430961721991864779559 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082P08LogArgument : Rat := ((2115713319273197143073485263007623664234481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082P08AtanArgument : Rat := ((1430961721991864779559 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082P08U_exact : q11EdgeS002G038082X - pinnedEdge 8 = q11EdgeS002G038082P08U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (40 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (1430961721991864779559 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 8) = N3.frac (1430961721991864779559) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P08U = N3.frac (1430961721991864779559) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1430961721991864779559 : Int) * 1260383001005667205000 = (1430961721991864779559 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 8) = q11EdgeS002G038082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P08LogArgument_exact : q11EdgeS002G038082P08U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P08LogArgument := by
  have hBridge1 : q11EdgeS002G038082P08U = N3.frac (1430961721991864779559) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1430961721991864779559 : Int) * (1430961721991864779559 : Int) * (1588565309224051698690396527212512025000000 : Int) = (2047651449805922905897860263007623664234481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082P08U * q11EdgeS002G038082P08U) = N3.frac (2047651449805922905897860263007623664234481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08U ^ 2) = (q11EdgeS002G038082P08U * q11EdgeS002G038082P08U) := pow_two q11EdgeS002G038082P08U
  have hBridge8 : (q11EdgeS002G038082P08U ^ 2) = N3.frac (2047651449805922905897860263007623664234481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2047651449805922905897860263007623664234481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (2115713319273197143073485263007623664234481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P08U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P08LogArgument = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2115713319273197143073485263007623664234481 : Int) * 1588565309224051698690396527212512025000000 = (2115713319273197143073485263007623664234481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P08U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P08AtanArgument_exact : q11EdgeS002G038082P08U / q11EdgeS002G038082Y = q11EdgeS002G038082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P08U = N3.frac (1430961721991864779559) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1430961721991864779559 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (1430961721991864779559 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P08U / q11EdgeS002G038082Y) = N3.frac (1430961721991864779559) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P08AtanArgument = N3.frac (1430961721991864779559) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1430961721991864779559 : Int) * 260886698525000000000 = (1430961721991864779559 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P08U / q11EdgeS002G038082Y) = q11EdgeS002G038082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P08LogK : Int := 0
def q11EdgeS002G038082P08LogDown : Rat := ((1464372526627 : Rat) / 1099511627776)
def q11EdgeS002G038082P08LogUp : Rat := ((366093131657 : Rat) / 274877906944)
def q11EdgeS002G038082P08LogY : Rat := ((364860898851 : Rat) / 2563884154403)
theorem q11EdgeS002G038082P08LogK_exact : logRed q11EdgeS002G038082P08LogArgument = q11EdgeS002G038082P08LogK := by
  have hBridge1 : q11EdgeS002G038082P08LogArgument = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-453628934748170054653660315260444941396079 : Int) * 2115713319273197143073485263007623664234481 + (604160731498796809191832606690947985090438 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P08LogArgument.num = (2115713319273197143073485263007623664234481 : Int) ∧ q11EdgeS002G038082P08LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-453628934748170054653660315260444941396079) (604160731498796809191832606690947985090438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2115713319273197143073485263007623664234481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2115713319273197143073485263007623664234481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2115713319273197143073485263007623664234481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2115713319273197143073485263007623664234481 : Int) * 1 * (1588565309224051698690396527212512025000000 : Int) = (2115713319273197143073485263007623664234481 : Int) * 1588565309224051698690396527212512025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P08LogArgument / pow2z (0 : Int)) = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2115713319273197143073485263007623664234481 : Int) * 3 ≤ (4 : Int) * 1588565309224051698690396527212512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7121279076615365541130319827177107296557 rfl
  have hBridge42 : (q11EdgeS002G038082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt45 : (2 : Int) * 1588565309224051698690396527212512025000000 ≤ (2115713319273197143073485263007623664234481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3170009339371488031839662734597846942703443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2115713319273197143073485263007623664234481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G038082P08LogDown_exact : rdn (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK) = q11EdgeS002G038082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogArgument = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2115713319273197143073485263007623664234481 : Int) * 1 * (1588565309224051698690396527212512025000000 : Int) = (2115713319273197143073485263007623664234481 : Int) * 1588565309224051698690396527212512025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK) = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1588565309224051698690396527212512025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464372526627 : Int) * 1588565309224051698690396527212512025000000 ≤ (2115713319273197143073485263007623664234481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1010849179153275540367177143201687581544256 rfl
  have hInt18 : (2115713319273197143073485263007623664234481 : Int) * 1099511627776 < ((1464372526627 : Int)+1) * 1588565309224051698690396527212512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577716130070776158323219384010824443455743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK)) = N3.frac (1464372526627) 1099511627776 := root129_rdn_cert (1464372526627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P08LogDown = N3.frac (1464372526627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464372526627 : Int) * 1099511627776 = (1464372526627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK)) = q11EdgeS002G038082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P08LogUp_exact : rup (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK) = q11EdgeS002G038082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogArgument = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2115713319273197143073485263007623664234481 : Int) * 1 * (1588565309224051698690396527212512025000000 : Int) = (2115713319273197143073485263007623664234481 : Int) * 1588565309224051698690396527212512025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK) = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1588565309224051698690396527212512025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464372526628 : Int)-1) * 1588565309224051698690396527212512025000000 < (2115713319273197143073485263007623664234481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010849179153275540367177143201687581544255 rfl
  have hInt18 : (2115713319273197143073485263007623664234481 : Int) * 1099511627776 ≤ (1464372526628 : Int) * 1588565309224051698690396527212512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577716130070776158323219384010824443455744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK)) = N3.frac (1464372526628) 1099511627776 := root129_rup_cert (1464372526628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P08LogUp = N3.frac (366093131657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464372526628 : Int) * 274877906944 = (366093131657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P08LogArgument / pow2z q11EdgeS002G038082P08LogK)) = q11EdgeS002G038082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P08LogY_exact : logCoordinate q11EdgeS002G038082P08LogDown = q11EdgeS002G038082P08LogY := by
  have hBridge1 : q11EdgeS002G038082P08LogDown = N3.frac (1464372526627) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1464372526627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364860898851 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P08LogDown - (1 : Rat)) = N3.frac (364860898851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1464372526627 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563884154403 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P08LogDown + (1 : Rat)) = N3.frac (2563884154403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364860898851 : Int) * 1099511627776 * (2563884154403 : Int) = (364860898851 : Int) * 1099511627776 * (2563884154403 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P08LogDown - (1 : Rat)) / (q11EdgeS002G038082P08LogDown + (1 : Rat))) = N3.frac (364860898851) (2563884154403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P08LogDown = ((q11EdgeS002G038082P08LogDown - (1 : Rat)) / (q11EdgeS002G038082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P08LogDown = N3.frac (364860898851) (2563884154403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt23 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364860898851 : Int) * 2563884154403 = (364860898851 : Int) * 2563884154403 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P08LogDown = q11EdgeS002G038082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P08LogH0 : Rat := ((4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468 : Rat) / 4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865)
def q11EdgeS002G038082P08LogH1 : Rat := ((727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009 : Rat) / 2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955)
def q11EdgeS002G038082P08LogH2 : Rat := ((22193075559193503350649684236423992751204791549188289119064116364310451629408 : Rat) / 109358141068109342452811381179576746358479324186978610498355127816542613632665)
def q11EdgeS002G038082P08LogH3 : Rat := ((482931119908479050595997712181617629522453308665575 : Rat) / 3327241454559813151547546873642327716370115502876637)
def q11EdgeS002G038082P08LogH4 : Rat := ((73506632808779886665232308 : Rat) / 650776693762679848084354491)
def q11EdgeS002G038082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P08LogP1 : Rat := ((133123475510359653120201 : Rat) / 6573501957198786344286409)
def q11EdgeS002G038082P08LogP2 : Rat := ((17721859731957326306778475169921890314954280401 : Rat) / 43210927981296274695422686670679580732079422115281)
def q11EdgeS002G038082P08LogP3 : Rat := ((2359195560025250015113865996197454232287089745249421869066880311480601 : Rat) / 284047119657426863513795795271627912619426816070074312982740591731279515929)
def q11EdgeS002G038082P08LogP4 : Rat := ((314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801 : Rat) / 1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961)
def q11EdgeS002G038082P08LogP5 : Rat := ((41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001 : Rat) / 12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049)
def q11EdgeS002G038082P08LogP6 : Rat := ((5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201 : Rat) / 80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041)
theorem q11EdgeS002G038082P08LogH6_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 6 0 = q11EdgeS002G038082P08LogH6 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P08LogH5_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 5 1 = q11EdgeS002G038082P08LogH5 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133123475510359653120201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6573501957198786344286409 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH6)) = q11EdgeS002G038082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 5 0 q11EdgeS002G038082P08LogH6 q11EdgeS002G038082P08LogH5 q11EdgeS002G038082P08LogH6_exact hBridge32
theorem q11EdgeS002G038082P08LogH4_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 4 2 = q11EdgeS002G038082P08LogH4 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH4 = N3.frac (73506632808779886665232308) (650776693762679848084354491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72308521529186649787150499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133123475510359653120201 : Int) * (1 : Int) * (72308521529186649787150499 : Int) = (133123475510359653120201 : Int) * 6573501957198786344286409 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH5) = N3.frac (133123475510359653120201) (72308521529186649787150499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72308521529186649787150499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650776693762679848084354491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72308521529186649787150499 + (133123475510359653120201 : Int) * 9) * (650776693762679848084354491 : Int) = (73506632808779886665232308 : Int) * 9 * 72308521529186649787150499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH5)) = N3.frac (73506632808779886665232308) (650776693762679848084354491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650776693762679848084354491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650776693762679848084354491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73506632808779886665232308 : Int) * 650776693762679848084354491 = (73506632808779886665232308 : Int) * 650776693762679848084354491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH5)) = q11EdgeS002G038082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 4 1 q11EdgeS002G038082P08LogH5 q11EdgeS002G038082P08LogH4 q11EdgeS002G038082P08LogH5_exact hBridge32
theorem q11EdgeS002G038082P08LogH3_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 3 3 = q11EdgeS002G038082P08LogH3 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH3 = N3.frac (482931119908479050595997712181617629522453308665575) (3327241454559813151547546873642327716370115502876637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P08LogH4 = N3.frac (73506632808779886665232308) (650776693762679848084354491) := rfl
  have hInt19 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650776693762679848084354491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (475320207794259021649649553377475388052873643268091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133123475510359653120201 : Int) * (73506632808779886665232308 : Int) * (475320207794259021649649553377475388052873643268091 : Int) = (1087273159174289849478308400591748781368523628212 : Int) * 6573501957198786344286409 * 650776693762679848084354491 := rfl
  have hBridge23 : ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH4) = N3.frac (1087273159174289849478308400591748781368523628212) (475320207794259021649649553377475388052873643268091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (475320207794259021649649553377475388052873643268091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3327241454559813151547546873642327716370115502876637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 475320207794259021649649553377475388052873643268091 + (1087273159174289849478308400591748781368523628212 : Int) * 7) * (3327241454559813151547546873642327716370115502876637 : Int) = (482931119908479050595997712181617629522453308665575 : Int) * 7 * 475320207794259021649649553377475388052873643268091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH4)) = N3.frac (482931119908479050595997712181617629522453308665575) (3327241454559813151547546873642327716370115502876637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3327241454559813151547546873642327716370115502876637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3327241454559813151547546873642327716370115502876637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (482931119908479050595997712181617629522453308665575 : Int) * 3327241454559813151547546873642327716370115502876637 = (482931119908479050595997712181617629522453308665575 : Int) * 3327241454559813151547546873642327716370115502876637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH4)) = q11EdgeS002G038082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 3 2 q11EdgeS002G038082P08LogH4 q11EdgeS002G038082P08LogH3 q11EdgeS002G038082P08LogH4_exact hBridge32
theorem q11EdgeS002G038082P08LogH2_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 2 4 = q11EdgeS002G038082P08LogH2 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH2 = N3.frac (22193075559193503350649684236423992751204791549188289119064116364310451629408) (109358141068109342452811381179576746358479324186978610498355127816542613632665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P08LogH3 = N3.frac (482931119908479050595997712181617629522453308665575) (3327241454559813151547546873642327716370115502876637) := rfl
  have hInt19 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3327241454559813151547546873642327716370115502876637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21871628213621868490562276235915349271695864837395722099671025563308522726533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133123475510359653120201 : Int) * (482931119908479050595997712181617629522453308665575 : Int) * (21871628213621868490562276235915349271695864837395722099671025563308522726533 : Int) = (64289469114326972017481600101728695901785342358513403878618160200385780575 : Int) * 6573501957198786344286409 * 3327241454559813151547546873642327716370115502876637 := rfl
  have hBridge23 : ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH3) = N3.frac (64289469114326972017481600101728695901785342358513403878618160200385780575) (21871628213621868490562276235915349271695864837395722099671025563308522726533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21871628213621868490562276235915349271695864837395722099671025563308522726533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109358141068109342452811381179576746358479324186978610498355127816542613632665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21871628213621868490562276235915349271695864837395722099671025563308522726533 + (64289469114326972017481600101728695901785342358513403878618160200385780575 : Int) * 5) * (109358141068109342452811381179576746358479324186978610498355127816542613632665 : Int) = (22193075559193503350649684236423992751204791549188289119064116364310451629408 : Int) * 5 * 21871628213621868490562276235915349271695864837395722099671025563308522726533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH3)) = N3.frac (22193075559193503350649684236423992751204791549188289119064116364310451629408) (109358141068109342452811381179576746358479324186978610498355127816542613632665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109358141068109342452811381179576746358479324186978610498355127816542613632665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109358141068109342452811381179576746358479324186978610498355127816542613632665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22193075559193503350649684236423992751204791549188289119064116364310451629408 : Int) * 109358141068109342452811381179576746358479324186978610498355127816542613632665 = (22193075559193503350649684236423992751204791549188289119064116364310451629408 : Int) * 109358141068109342452811381179576746358479324186978610498355127816542613632665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH3)) = q11EdgeS002G038082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 2 3 q11EdgeS002G038082P08LogH3 q11EdgeS002G038082P08LogH2 q11EdgeS002G038082P08LogH3_exact hBridge32
theorem q11EdgeS002G038082P08LogH1_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 1 5 = q11EdgeS002G038082P08LogH1 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH1 = N3.frac (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009) (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P08LogH2 = N3.frac (22193075559193503350649684236423992751204791549188289119064116364310451629408) (109358141068109342452811381179576746358479324186978610498355127816542613632665) := rfl
  have hInt19 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109358141068109342452811381179576746358479324186978610498355127816542613632665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (718865954346837737984425661339435206268002184835420144630584133131264398414744859312455187754677949985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133123475510359653120201 : Int) * (22193075559193503350649684236423992751204791549188289119064116364310451629408 : Int) * (718865954346837737984425661339435206268002184835420144630584133131264398414744859312455187754677949985 : Int) = (2954419350703857707523036678388011956127553883960371576503138733694592952567934681764432071730471008 : Int) * 6573501957198786344286409 * 109358141068109342452811381179576746358479324186978610498355127816542613632665 := rfl
  have hBridge23 : ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH2) = N3.frac (2954419350703857707523036678388011956127553883960371576503138733694592952567934681764432071730471008) (718865954346837737984425661339435206268002184835420144630584133131264398414744859312455187754677949985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (718865954346837737984425661339435206268002184835420144630584133131264398414744859312455187754677949985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 718865954346837737984425661339435206268002184835420144630584133131264398414744859312455187754677949985 + (2954419350703857707523036678388011956127553883960371576503138733694592952567934681764432071730471008 : Int) * 3) * (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 : Int) = (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009 : Int) * 3 * 718865954346837737984425661339435206268002184835420144630584133131264398414744859312455187754677949985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH2)) = N3.frac (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009) (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009 : Int) * 2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 = (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009 : Int) * 2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH2)) = q11EdgeS002G038082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 1 4 q11EdgeS002G038082P08LogH2 q11EdgeS002G038082P08LogH1 q11EdgeS002G038082P08LogH2_exact hBridge32
theorem q11EdgeS002G038082P08LogH0_exact : hsum (q11EdgeS002G038082P08LogY ^ 2) 0 6 = q11EdgeS002G038082P08LogH0 := by
  have hBridge1 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt2 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge6 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge8 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P08LogH0 = N3.frac (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468) (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P08LogH1 = N3.frac (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009) (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955) := rfl
  have hInt19 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133123475510359653120201 : Int) * (727729212398949311106994771374599242136384846487301259360093549332348177272448663357748483969869363009 : Int) * (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) = (32292613994988282349594695937646060460496218482172546483214954726102187943187529992178538636650245941399284119088847726681603 : Int) * 6573501957198786344286409 * 2156597863040513213953276984018305618804006554506260433891752399393793195244234577937365563264033849955 := rfl
  have hBridge23 : ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH1) = N3.frac (32292613994988282349594695937646060460496218482172546483214954726102187943187529992178538636650245941399284119088847726681603) (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 + (32292613994988282349594695937646060460496218482172546483214954726102187943187529992178538636650245941399284119088847726681603 : Int) * 1) * (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) = (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468 : Int) * 1 * 4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH1)) = N3.frac (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468) (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468 : Int) * 4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 = (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468 : Int) * 4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P08LogY ^ 2) * q11EdgeS002G038082P08LogH1)) = q11EdgeS002G038082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 0 5 q11EdgeS002G038082P08LogH1 q11EdgeS002G038082P08LogH0 q11EdgeS002G038082P08LogH1_exact hBridge32
theorem q11EdgeS002G038082P08LogP0_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P08LogP0 := by
  have hBridge1 : q11EdgeS002G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P08LogP1_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P08LogP1 := by
  have hBridge1 : q11EdgeS002G038082P08LogP1 = N3.frac (133123475510359653120201) (6573501957198786344286409) := rfl
  have hBridge2 : q11EdgeS002G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt4 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge8 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge10 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133123475510359653120201 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 1 * 6573501957198786344286409 := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogP0 * (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133123475510359653120201 : Int) * 6573501957198786344286409 = (133123475510359653120201 : Int) * 6573501957198786344286409 := rfl
  have hBridge19 : (q11EdgeS002G038082P08LogP0 * (q11EdgeS002G038082P08LogY ^ 2)) = q11EdgeS002G038082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 0 q11EdgeS002G038082P08LogP0 q11EdgeS002G038082P08LogP1 q11EdgeS002G038082P08LogP0_exact hBridge19
theorem q11EdgeS002G038082P08LogP2_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P08LogP2 := by
  have hBridge1 : q11EdgeS002G038082P08LogP2 = N3.frac (17721859731957326306778475169921890314954280401) (43210927981296274695422686670679580732079422115281) := rfl
  have hBridge2 : q11EdgeS002G038082P08LogP1 = N3.frac (133123475510359653120201) (6573501957198786344286409) := rfl
  have hBridge3 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt4 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge8 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge10 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge9.trans hBridge8
  have hInt11 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43210927981296274695422686670679580732079422115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133123475510359653120201 : Int) * (133123475510359653120201 : Int) * (43210927981296274695422686670679580732079422115281 : Int) = (17721859731957326306778475169921890314954280401 : Int) * 6573501957198786344286409 * 6573501957198786344286409 := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogP1 * (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (17721859731957326306778475169921890314954280401) (43210927981296274695422686670679580732079422115281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43210927981296274695422686670679580732079422115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43210927981296274695422686670679580732079422115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17721859731957326306778475169921890314954280401 : Int) * 43210927981296274695422686670679580732079422115281 = (17721859731957326306778475169921890314954280401 : Int) * 43210927981296274695422686670679580732079422115281 := rfl
  have hBridge19 : (q11EdgeS002G038082P08LogP1 * (q11EdgeS002G038082P08LogY ^ 2)) = q11EdgeS002G038082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 1 q11EdgeS002G038082P08LogP1 q11EdgeS002G038082P08LogP2 q11EdgeS002G038082P08LogP1_exact hBridge19
theorem q11EdgeS002G038082P08LogP3_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P08LogP3 := by
  have hBridge1 : q11EdgeS002G038082P08LogP3 = N3.frac (2359195560025250015113865996197454232287089745249421869066880311480601) (284047119657426863513795795271627912619426816070074312982740591731279515929) := rfl
  have hBridge2 : q11EdgeS002G038082P08LogP2 = N3.frac (17721859731957326306778475169921890314954280401) (43210927981296274695422686670679580732079422115281) := rfl
  have hBridge3 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt4 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge8 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge10 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge9.trans hBridge8
  have hInt11 : (43210927981296274695422686670679580732079422115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284047119657426863513795795271627912619426816070074312982740591731279515929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17721859731957326306778475169921890314954280401 : Int) * (133123475510359653120201 : Int) * (284047119657426863513795795271627912619426816070074312982740591731279515929 : Int) = (2359195560025250015113865996197454232287089745249421869066880311480601 : Int) * 43210927981296274695422686670679580732079422115281 * 6573501957198786344286409 := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogP2 * (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (2359195560025250015113865996197454232287089745249421869066880311480601) (284047119657426863513795795271627912619426816070074312982740591731279515929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284047119657426863513795795271627912619426816070074312982740591731279515929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284047119657426863513795795271627912619426816070074312982740591731279515929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2359195560025250015113865996197454232287089745249421869066880311480601 : Int) * 284047119657426863513795795271627912619426816070074312982740591731279515929 = (2359195560025250015113865996197454232287089745249421869066880311480601 : Int) * 284047119657426863513795795271627912619426816070074312982740591731279515929 := rfl
  have hBridge19 : (q11EdgeS002G038082P08LogP2 * (q11EdgeS002G038082P08LogY ^ 2)) = q11EdgeS002G038082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 2 q11EdgeS002G038082P08LogP2 q11EdgeS002G038082P08LogP3 q11EdgeS002G038082P08LogP2_exact hBridge19
theorem q11EdgeS002G038082P08LogP4_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P08LogP4 := by
  have hBridge1 : q11EdgeS002G038082P08LogP4 = N3.frac (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801) (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961) := rfl
  have hBridge2 : q11EdgeS002G038082P08LogP3 = N3.frac (2359195560025250015113865996197454232287089745249421869066880311480601) (284047119657426863513795795271627912619426816070074312982740591731279515929) := rfl
  have hBridge3 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt4 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge8 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge10 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge9.trans hBridge8
  have hInt11 : (284047119657426863513795795271627912619426816070074312982740591731279515929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2359195560025250015113865996197454232287089745249421869066880311480601 : Int) * (133123475510359653120201 : Int) * (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 : Int) = (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801 : Int) * 284047119657426863513795795271627912619426816070074312982740591731279515929 * 6573501957198786344286409 := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogP3 * (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801) (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801 : Int) * 1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 = (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801 : Int) * 1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 := rfl
  have hBridge19 : (q11EdgeS002G038082P08LogP3 * (q11EdgeS002G038082P08LogY ^ 2)) = q11EdgeS002G038082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 3 q11EdgeS002G038082P08LogP3 q11EdgeS002G038082P08LogP4 q11EdgeS002G038082P08LogP3_exact hBridge19
theorem q11EdgeS002G038082P08LogP5_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P08LogP5 := by
  have hBridge1 : q11EdgeS002G038082P08LogP5 = N3.frac (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001) (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049) := rfl
  have hBridge2 : q11EdgeS002G038082P08LogP4 = N3.frac (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801) (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961) := rfl
  have hBridge3 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt4 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge8 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge10 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge9.trans hBridge8
  have hInt11 : (1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314064312359170597412965296560494375930048452606818495891671932489690227851954522911732720801 : Int) * (133123475510359653120201 : Int) * (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 : Int) = (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001 : Int) * 1867184297004773345414092626855675860436369311260831544495023722418868567311025608603779708453708961 * 6573501957198786344286409 := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogP4 * (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001) (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001 : Int) * 12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 = (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001 : Int) * 12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 := rfl
  have hBridge19 : (q11EdgeS002G038082P08LogP4 * (q11EdgeS002G038082P08LogY ^ 2)) = q11EdgeS002G038082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 4 q11EdgeS002G038082P08LogP4 q11EdgeS002G038082P08LogP5 q11EdgeS002G038082P08LogP4_exact hBridge19
theorem q11EdgeS002G038082P08LogP6_exact : (q11EdgeS002G038082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P08LogP6 := by
  have hBridge1 : q11EdgeS002G038082P08LogP6 = N3.frac (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201) (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041) := rfl
  have hBridge2 : q11EdgeS002G038082P08LogP5 = N3.frac (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001) (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049) := rfl
  have hBridge3 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hInt4 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge8 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge10 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge9.trans hBridge8
  have hInt11 : (12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41809332795023991558500712205906890475056251749371551894143178262040767885146560353184678827279150100257426826001001 : Int) * (133123475510359653120201 : Int) * (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 : Int) = (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201 : Int) * 12273939630811717564931542289219412793592833416658125662716429847280799894745006034260604370237049145401435317115746913811049 * 6573501957198786344286409 := rfl
  have hBridge15 : (q11EdgeS002G038082P08LogP5 * (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201) (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201 : Int) * 80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 = (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201 : Int) * 80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 := rfl
  have hBridge19 : (q11EdgeS002G038082P08LogP5 * (q11EdgeS002G038082P08LogY ^ 2)) = q11EdgeS002G038082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08LogY ^ 2) 5 q11EdgeS002G038082P08LogP5 q11EdgeS002G038082P08LogP6 q11EdgeS002G038082P08LogP5_exact hBridge19
def q11EdgeS002G038082P08LogPositive : QI := ⟨((157538429965 : Rat) / 549755813888), ((39384607497 : Rat) / 137438953472)⟩
theorem q11EdgeS002G038082P08LogPositive_exact : logPos q11EdgeS002G038082P08LogArgument q11EdgeS002G038082P08LogK = q11EdgeS002G038082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P08LogArgument q11EdgeS002G038082P08LogK q11EdgeS002G038082P08LogDown q11EdgeS002G038082P08LogUp q11EdgeS002G038082P08LogY q11EdgeS002G038082P08LogH0 q11EdgeS002G038082P08LogP6 q11EdgeS002G038082P08LogPositive
    q11EdgeS002G038082P08LogDown_exact q11EdgeS002G038082P08LogUp_exact q11EdgeS002G038082P08LogY_exact q11EdgeS002G038082P08LogH0_exact q11EdgeS002G038082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P08LogDown = N3.frac (1464372526627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P08LogUp = N3.frac (366093131657) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G038082P08LogY = N3.frac (364860898851) (2563884154403) := rfl
  have hBridge7 : q11EdgeS002G038082P08LogH0 = N3.frac (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468) (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865) := rfl
  have hBridge8 : q11EdgeS002G038082P08LogP6 = N3.frac (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201) (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1464372526627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464372526626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563884154403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563884154402 rfl
  have hInt15 : (0 : Int) * 2563884154403 ≤ (364860898851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364860898851 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G038082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364860898851 : Int) * (4757759371857499544848238477287119985993737083895550926629040445929210147420014853182511221177914166920951881208651409543935468 : Int) * (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) = (1735920360932696437418651677206982146094761442886702307689717648541365478304136837959941842112367429932105354442307929563728414830419347268 : Int) * 2563884154403 * 4725466757862511262498643781349473925533240865413378380145825491203107959476827323190332682541263920979552597089562561817253865 := rfl
  have hBridge21 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0) = N3.frac (1735920360932696437418651677206982146094761442886702307689717648541365478304136837959941842112367429932105354442307929563728414830419347268) (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1735920360932696437418651677206982146094761442886702307689717648541365478304136837959941842112367429932105354442307929563728414830419347268 : Int) * (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) = (3471840721865392874837303354413964292189522885773404615379435297082730956608273675919883684224734859864210708884615859127456829660838694536 : Int) * 1 * 12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) = N3.frac (3471840721865392874837303354413964292189522885773404615379435297082730956608273675919883684224734859864210708884615859127456829660838694536) (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206861265756868601441072248842569977211778269337342585013600470654494674778151889514064054099961646295440797836951774558413859351642716127233460195930143719729523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364860898851 : Int) * (5565803690442853047093768668591272277466738334372097994573316747079942711899284538505676498803717088612652612655550293390280209924799321201 : Int) * (206861265756868601441072248842569977211778269337342585013600470654494674778151889514064054099961646295440797836951774558413859351642716127233460195930143719729523 : Int) = (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * 2563884154403 * 80682766185680574500809905672026547119083123304155374222117000861569162547638069690790683054618621830457903457707176681180840571288478495352564733041 := rfl
  have hBridge31 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) = N3.frac (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051) (206861265756868601441072248842569977211778269337342585013600470654494674778151889514064054099961646295440797836951774558413859351642716127233460195930143719729523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563884154403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364860898851 : Int) * (364860898851 : Int) * (6573501957198786344286409 : Int) = (133123475510359653120201 : Int) * 2563884154403 * 2563884154403 := rfl
  have hBridge36 : (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) = N3.frac (133123475510359653120201) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G038082P08LogY ^ 2) = (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogY) := pow_two q11EdgeS002G038082P08LogY
  have hBridge38 : (q11EdgeS002G038082P08LogY ^ 2) = N3.frac (133123475510359653120201) (6573501957198786344286409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6573501957198786344286409 - (133123475510359653120201 : Int) * 1) * (6573501957198786344286409 : Int) = (6440378481688426691166208 : Int) * 1 * 6573501957198786344286409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2)) = N3.frac (6440378481688426691166208) (6573501957198786344286409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206861265756868601441072248842569977211778269337342585013600470654494674778151889514064054099961646295440797836951774558413859351642716127233460195930143719729523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6573501957198786344286409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202672008519960209044817225390698917281295310822874271577872294830276376794940716999375324982442679868023912191722101915553877837308141124843161516796796915941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6440378481688426691166208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * 6573501957198786344286409 * (202672008519960209044817225390698917281295310822874271577872294830276376794940716999375324982442679868023912191722101915553877837308141124843161516796796915941376 : Int) = (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * 206861265756868601441072248842569977211778269337342585013600470654494674778151889514064054099961646295440797836951774558413859351642716127233460195930143719729523 * (6440378481688426691166208 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))) = N3.frac (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051) (202672008519960209044817225390698917281295310822874271577872294830276376794940716999375324982442679868023912191722101915553877837308141124843161516796796915941376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202672008519960209044817225390698917281295310822874271577872294830276376794940716999375324982442679868023912191722101915553877837308141124843161516796796915941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * (101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 : Int) = (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * 1 * 202672008519960209044817225390698917281295310822874271577872294830276376794940716999375324982442679868023912191722101915553877837308141124843161516796796915941376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2)))) = N3.frac (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051) (101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G038082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G038082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G038082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((366093131657 : Int) * 1099511627776 - (1464372526627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G038082P08LogUp - q11EdgeS002G038082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464372526627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1464372526627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1464372526627 : Int) = (1 : Int) * 1099511627776 * (1464372526627 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G038082P08LogUp - q11EdgeS002G038082P08LogDown) / q11EdgeS002G038082P08LogDown) = N3.frac (1) (1464372526627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3471840721865392874837303354413964292189522885773404615379435297082730956608273675919883684224734859864210708884615859127456829660838694536 : Int) * 101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 - (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * 12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595) * (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) = (11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109 : Int) * 12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 * 101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) = N3.frac (11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109) (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G038082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109 : Int) * 1 + (0 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) * (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) = (11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogK : Rat) * L2.lo)) = N3.frac (11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109) (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3471840721865392874837303354413964292189522885773404615379435297082730956608273675919883684224734859864210708884615859127456829660838694536 : Int) * 101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 + (2030744137323192321011536669703273135090192021934222262994674868559919327417159490102987847719350843171121248824917618100414401539919251449191520840051 : Int) * 12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595) * (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) = (11179984139257581627930822226977360179787342039503065273041570007368890281887930009311512272027581029553464264054145435951749049074499315545071341470162204582139379 : Int) * 12115549342641810639985399276279510377794690247088503557223661673343682565808764211791092102001563089195512421842235667661996340681108517595 * 101336004259980104522408612695349458640647655411437135788936147415138188397470358499687662491221339934011956095861050957776938918654070562421580758398398457970688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) = N3.frac (11179984139257581627930822226977360179787342039503065273041570007368890281887930009311512272027581029553464264054145435951749049074499315545071341470162204582139379) (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464372526627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11179984139257581627930822226977360179787342039503065273041570007368890281887930009311512272027581029553464264054145435951749049074499315545071341470162204582139379 : Int) * 1464372526627 + (1 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) * (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) = (11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 * 1464372526627 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogUp - q11EdgeS002G038082P08LogDown) / q11EdgeS002G038082P08LogDown)) = N3.frac (11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819) (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G038082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819 : Int) * 1 + (0 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) * (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Int) = (11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogUp - q11EdgeS002G038082P08LogDown) / q11EdgeS002G038082P08LogDown)) + ((q11EdgeS002G038082P08LogK : Rat) * L2.hi)) = N3.frac (11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819) (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315076859930 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 ≤ (11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11949851596746710767720169559935561969687499160504902008891081503762756678707695324262659269232553704443795349887866437093893723661260450556951745416232819893469184 rfl
  have hInt114 : (11179984137693908642191964139798476944115821725483617416152218864862990633096792127200299464648280386809564114812382074356562483137180226359333517854284733535300109 : Int) * 1099511627776 < ((315076859930 : Int)+1) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27064510043345629473407146327773979606961848172898395269849335251065445854318392698117090789887662170150807747018638181650227760020556715975356846567150586425245695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogK : Rat) * L2.lo))) = N3.frac (315076859930) 1099511627776 := root129_rdn_cert (315076859930 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315076859976 : Int)-1) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 < (11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4873808489950754696840881144489869844913951400055933996888263223797033915720606843315151451377857679552793117505384041235001470244212942812360532951739643193196543 rfl
  have hInt118 : (11179984139284224002689079314947132785129612793104355922238981991750768191107452442124749525188447824132521216173940869834257418105735411066503423619588158155576819 : Int) * 1099511627776 ≤ (315076859976 : Int) * 39014361640092340241127315887709541576649347333403297278740416754828202533026088022379750059120215874594603096906504618744121483681817166532308591983383406318714880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34140553150141585544286434743219671731735395933347363281852153531031168617305481179064598607742358195041809979401120577509120013437604223719948059031643763125518336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogUp - q11EdgeS002G038082P08LogDown) / q11EdgeS002G038082P08LogDown)) + ((q11EdgeS002G038082P08LogK : Rat) * L2.hi))) = N3.frac (315076859976) 1099511627776 := root129_rup_cert (315076859976 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G038082P08LogPositive.lo = N3.frac (157538429965) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G038082P08LogPositive.hi = N3.frac (39384607497) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315076859930 : Int) * 549755813888 = (157538429965 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogK : Rat) * L2.lo))) = q11EdgeS002G038082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315076859976 : Int) * 137438953472 = (39384607497 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P08LogY * q11EdgeS002G038082P08LogP6) / ((1 : Rat) - (q11EdgeS002G038082P08LogY ^ 2))))) + ((q11EdgeS002G038082P08LogUp - q11EdgeS002G038082P08LogDown) / q11EdgeS002G038082P08LogDown)) + ((q11EdgeS002G038082P08LogK : Rat) * L2.hi))) = q11EdgeS002G038082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G038082P08LogValue : QI := ⟨((157538429965 : Rat) / 549755813888), ((39384607497 : Rat) / 137438953472)⟩
theorem q11EdgeS002G038082P08LogValue_exact : logI q11EdgeS002G038082P08LogArgument = q11EdgeS002G038082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P08LogArgument q11EdgeS002G038082P08LogK q11EdgeS002G038082P08LogPositive q11EdgeS002G038082P08LogValue q11EdgeS002G038082P08LogK_exact q11EdgeS002G038082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P08LogArgument = N3.frac (2115713319273197143073485263007623664234481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (2115713319273197143073485263007623664234481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115713319273197143073485263007623664234480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P08LogPositive.lo = N3.frac (157538429965) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G038082P08LogPositive.hi = N3.frac (39384607497) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G038082P08LogValue.lo = N3.frac (157538429965) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G038082P08LogValue.hi = N3.frac (39384607497) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157538429965 : Int) * 549755813888 = (157538429965 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G038082P08LogPositive.lo = q11EdgeS002G038082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39384607497 : Int) * 137438953472 = (39384607497 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G038082P08LogPositive.hi = q11EdgeS002G038082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P08AtanMagnitude : Rat := ((1430961721991864779559 : Rat) / 260886698525000000000)
def q11EdgeS002G038082P08AtanReduced : Rat := ((260886698525000000000 : Rat) / 1430961721991864779559)
def q11EdgeS002G038082P08AtanRatio : Rat := ((-387414927891864779559 : Rat) / 5984733586492459118236)
def q11EdgeS002G038082P08AtanDown : Rat := ((-17793908945 : Rat) / 274877906944)
def q11EdgeS002G038082P08AtanUp : Rat := ((-71175635779 : Rat) / 1099511627776)
def q11EdgeS002G038082P08AtanIndex : Nat := 1
theorem q11EdgeS002G038082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P08AtanArgument = q11EdgeS002G038082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P08AtanArgument = N3.frac (1430961721991864779559) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (1430961721991864779559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430961721991864779559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P08AtanMagnitude = N3.frac (1430961721991864779559) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1430961721991864779559 : Int) * 260886698525000000000 = (1430961721991864779559 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082P08AtanArgument = q11EdgeS002G038082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P08AtanMagnitude = q11EdgeS002G038082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P08AtanMagnitude = N3.frac (1430961721991864779559) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (1430961721991864779559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170075023466864779558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (1430961721991864779559 : Int) = (260886698525000000000 : Int) * 1 * (1430961721991864779559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P08AtanMagnitude) = N3.frac (260886698525000000000) (1430961721991864779559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P08AtanReduced = N3.frac (260886698525000000000) (1430961721991864779559) := rfl
  have hInt14 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 1430961721991864779559 = (260886698525000000000 : Int) * 1430961721991864779559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P08AtanMagnitude) = q11EdgeS002G038082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P08AtanIndex_exact : atIdx q11EdgeS002G038082P08AtanReduced = q11EdgeS002G038082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P08AtanReduced = N3.frac (260886698525000000000) (1430961721991864779559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1430961721991864779559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1430961721991864779558 rfl
  have hInt12 : (1 : Int) * 1430961721991864779559 ≤ (260886698525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656131866208135220441 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1430961721991864779559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1430961721991864779558 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (260886698525000000000 : Int) * 8 < (3 : Int) * 1430961721991864779559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2205791577775594338676 rfl
  have hBridge25 : q11EdgeS002G038082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G038082P08AtanIndex]
theorem q11EdgeS002G038082P08AtanRatio_exact : (q11EdgeS002G038082P08AtanReduced - (q11EdgeS002G038082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P08AtanReduced * ((q11EdgeS002G038082P08AtanIndex : Rat) / 4)) = q11EdgeS002G038082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P08AtanReduced = N3.frac (260886698525000000000) (1430961721991864779559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G038082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G038082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5723846887967459118236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 4 - (1 : Int) * 1430961721991864779559) * (5723846887967459118236 : Int) = (-387414927891864779559 : Int) * 1430961721991864779559 * 4 := rfl
  have hBridge16 : (q11EdgeS002G038082P08AtanReduced - ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-387414927891864779559) (5723846887967459118236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (1 : Int) * (1430961721991864779559 : Int) = (65221674631250000000 : Int) * 1430961721991864779559 * 4 := rfl
  have hBridge22 : (q11EdgeS002G038082P08AtanReduced * ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (65221674631250000000) (1430961721991864779559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1430961721991864779559 + (65221674631250000000 : Int) * 1) * (1430961721991864779559 : Int) = (1496183396623114779559 : Int) * 1 * 1430961721991864779559 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P08AtanReduced * ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1496183396623114779559) (1430961721991864779559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5723846887967459118236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1430961721991864779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5984733586492459118236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1496183396623114779559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-387414927891864779559 : Int) * 1430961721991864779559 * (5984733586492459118236 : Int) = (-387414927891864779559 : Int) * 5723846887967459118236 * (1496183396623114779559 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P08AtanReduced - ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P08AtanReduced * ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-387414927891864779559) (5984733586492459118236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P08AtanRatio = N3.frac (-387414927891864779559) (5984733586492459118236) := rfl
  have hInt35 : (5984733586492459118236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5984733586492459118236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-387414927891864779559 : Int) * 5984733586492459118236 = (-387414927891864779559 : Int) * 5984733586492459118236 := rfl
  have hBridge38 : ((q11EdgeS002G038082P08AtanReduced - ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P08AtanReduced * ((q11EdgeS002G038082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P08AtanDown_exact : rdn q11EdgeS002G038082P08AtanRatio = q11EdgeS002G038082P08AtanDown := by
  have hBridge1 : q11EdgeS002G038082P08AtanRatio = N3.frac (-387414927891864779559) (5984733586492459118236) := rfl
  have hInt2 : 0 < (5984733586492459118236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71175635780 : Int) * 5984733586492459118236 ≤ (-387414927891864779559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414490035105990653296 rfl
  have hInt4 : (-387414927891864779559 : Int) * 1099511627776 < ((-71175635780 : Int)+1) * 5984733586492459118236 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4570243551386468464939 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P08AtanRatio) = N3.frac (-71175635780) 1099511627776 := root129_rdn_cert (-71175635780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71175635780 : Int) * 274877906944 = (-17793908945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P08AtanRatio) = q11EdgeS002G038082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P08AtanUp_exact : rup q11EdgeS002G038082P08AtanRatio = q11EdgeS002G038082P08AtanUp := by
  have hBridge1 : q11EdgeS002G038082P08AtanRatio = N3.frac (-387414927891864779559) (5984733586492459118236) := rfl
  have hInt2 : 0 < (5984733586492459118236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71175635779 : Int)-1) * 5984733586492459118236 < (-387414927891864779559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414490035105990653295 rfl
  have hInt4 : (-387414927891864779559 : Int) * 1099511627776 ≤ (-71175635779 : Int) * 5984733586492459118236 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4570243551386468464940 rfl
  have hBridge5 : (rup q11EdgeS002G038082P08AtanRatio) = N3.frac (-71175635779) 1099511627776 := root129_rup_cert (-71175635779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P08AtanUp = N3.frac (-71175635779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71175635779 : Int) * 1099511627776 = (-71175635779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P08AtanRatio) = q11EdgeS002G038082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P08AtanH0 : Rat := ((1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G038082P08AtanH1 : Rat := ((7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G038082P08AtanH2 : Rat := ((298040033448101826548961193488609455661688760587497674496483970534212133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G038082P08AtanH3 : Rat := ((563354302413061398341868387221603753340896679679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G038082P08AtanH4 : Rat := ((828286892225170998493271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G038082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P08AtanP1 : Rat := ((316623195542951013025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G038082P08AtanP2 : Rat := ((100250247955829794239720032294873719650625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G038082P08AtanP3 : Rat := ((31741553861748022011997974767639400464202572845631692824390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G038082P08AtanP4 : Rat := ((10050112215205355838592816453163668687198503211546590550664218180595388272062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G038082P08AtanP5 : Rat := ((3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G038082P08AtanP6 : Rat := ((1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G038082P08AtanH6_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 6 0 = q11EdgeS002G038082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P08AtanH5_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 5 1 = q11EdgeS002G038082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-316623195542951013025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH6)) = q11EdgeS002G038082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P08AtanDown ^ 2) 5 0 q11EdgeS002G038082P08AtanH6 q11EdgeS002G038082P08AtanH5 q11EdgeS002G038082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ac1f76084d1588d : q11EdgeS002G038082P08AtanH4 = N3.frac (828286892225170998493271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanH4_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 4 2 = q11EdgeS002G038082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH4 = N3.frac (828286892225170998493271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ac1f76084d1588d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-316623195542951013025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-316623195542951013025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH5) = N3.frac (-316623195542951013025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-316623195542951013025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828286892225170998493271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH5)) = N3.frac (828286892225170998493271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828286892225170998493271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828286892225170998493271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH5)) = q11EdgeS002G038082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P08AtanDown ^ 2) 4 1 q11EdgeS002G038082P08AtanH5 q11EdgeS002G038082P08AtanH4 q11EdgeS002G038082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3dfd24a7141e4bc9 : q11EdgeS002G038082P08AtanH3 = N3.frac (563354302413061398341868387221603753340896679679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanH3_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 3 3 = q11EdgeS002G038082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH3 = N3.frac (563354302413061398341868387221603753340896679679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3dfd24a7141e4bc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P08AtanH4 = N3.frac (828286892225170998493271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ac1f76084d1588d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-316623195542951013025 : Int) * (828286892225170998493271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-262254842642673508173265240056617238095854775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH4) = N3.frac (-262254842642673508173265240056617238095854775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-262254842642673508173265240056617238095854775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563354302413061398341868387221603753340896679679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH4)) = N3.frac (563354302413061398341868387221603753340896679679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563354302413061398341868387221603753340896679679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563354302413061398341868387221603753340896679679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH4)) = q11EdgeS002G038082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P08AtanDown ^ 2) 3 2 q11EdgeS002G038082P08AtanH4 q11EdgeS002G038082P08AtanH3 q11EdgeS002G038082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6fb11e038ab4ed61 : q11EdgeS002G038082P08AtanH2 = N3.frac (298040033448101826548961193488609455661688760587497674496483970534212133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanH2_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 2 4 = q11EdgeS002G038082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH2 = N3.frac (298040033448101826548961193488609455661688760587497674496483970534212133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6fb11e038ab4ed61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P08AtanH3 = N3.frac (563354302413061398341868387221603753340896679679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3dfd24a7141e4bc9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-316623195542951013025 : Int) * (563354302413061398341868387221603753340896679679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-178371039452893498861333959252841849519979353926438634798571981818975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH3) = N3.frac (-178371039452893498861333959252841849519979353926438634798571981818975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-178371039452893498861333959252841849519979353926438634798571981818975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298040033448101826548961193488609455661688760587497674496483970534212133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH3)) = N3.frac (298040033448101826548961193488609455661688760587497674496483970534212133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298040033448101826548961193488609455661688760587497674496483970534212133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298040033448101826548961193488609455661688760587497674496483970534212133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH3)) = q11EdgeS002G038082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P08AtanDown ^ 2) 2 3 q11EdgeS002G038082P08AtanH3 q11EdgeS002G038082P08AtanH2 q11EdgeS002G038082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_988d711c6c1d8639 : q11EdgeS002G038082P08AtanH1 = N3.frac (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanH1_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 1 5 = q11EdgeS002G038082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH1 = N3.frac (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_988d711c6c1d8639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P08AtanH2 = N3.frac (298040033448101826548961193488609455661688760587497674496483970534212133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6fb11e038ab4ed61
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-316623195542951013025 : Int) * (298040033448101826548961193488609455661688760587497674496483970534212133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-18873277558013201017983937500297608344973654444582264999477065506905156192089932606519206465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH2) = N3.frac (-18873277558013201017983937500297608344973654444582264999477065506905156192089932606519206465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-18873277558013201017983937500297608344973654444582264999477065506905156192089932606519206465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH2)) = N3.frac (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH2)) = q11EdgeS002G038082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P08AtanDown ^ 2) 1 4 q11EdgeS002G038082P08AtanH2 q11EdgeS002G038082P08AtanH1 q11EdgeS002G038082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e769e805aeb8b716 : q11EdgeS002G038082P08AtanH0 = N3.frac (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanH0_exact : hsum (-q11EdgeS002G038082P08AtanDown ^ 2) 0 6 = q11EdgeS002G038082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge8 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (-316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P08AtanH0 = N3.frac (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e769e805aeb8b716
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P08AtanH1 = N3.frac (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_988d711c6c1d8639
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-316623195542951013025 : Int) * (7510011690974247373830191326860764074901253528544718117351698035306888127733202533447317495231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-2377843900161187321666535426179992696785074949306014930855990026443265002984231819435271941982153962549477056383775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH1) = N3.frac (-2377843900161187321666535426179992696785074949306014930855990026443265002984231819435271941982153962549477056383775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-2377843900161187321666535426179992696785074949306014930855990026443265002984231819435271941982153962549477056383775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH1)) = N3.frac (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P08AtanDown ^ 2)) * q11EdgeS002G038082P08AtanH1)) = q11EdgeS002G038082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P08AtanDown ^ 2) 0 5 q11EdgeS002G038082P08AtanH1 q11EdgeS002G038082P08AtanH0 q11EdgeS002G038082P08AtanH1_exact hBridge33
theorem q11EdgeS002G038082P08AtanP0_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b83e51a48b196343 : q11EdgeS002G038082P08AtanP1 = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanP1_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP1 = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b83e51a48b196343
  have hBridge2 : q11EdgeS002G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge10 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (316623195542951013025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08AtanP0 * (q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316623195542951013025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (316623195542951013025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P08AtanP0 * (q11EdgeS002G038082P08AtanDown ^ 2)) = q11EdgeS002G038082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08AtanDown ^ 2) 0 q11EdgeS002G038082P08AtanP0 q11EdgeS002G038082P08AtanP1 q11EdgeS002G038082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e0c7b376b57c9a7 : q11EdgeS002G038082P08AtanP2 = N3.frac (100250247955829794239720032294873719650625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanP2_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP2 = N3.frac (100250247955829794239720032294873719650625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e0c7b376b57c9a7
  have hBridge2 : q11EdgeS002G038082P08AtanP1 = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b83e51a48b196343
  have hBridge3 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge10 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316623195542951013025 : Int) * (316623195542951013025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (100250247955829794239720032294873719650625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08AtanP1 * (q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (100250247955829794239720032294873719650625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100250247955829794239720032294873719650625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (100250247955829794239720032294873719650625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P08AtanP1 * (q11EdgeS002G038082P08AtanDown ^ 2)) = q11EdgeS002G038082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08AtanDown ^ 2) 1 q11EdgeS002G038082P08AtanP1 q11EdgeS002G038082P08AtanP2 q11EdgeS002G038082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_79de871b3b574209 : q11EdgeS002G038082P08AtanP3 = N3.frac (31741553861748022011997974767639400464202572845631692824390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanP3_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP3 = N3.frac (31741553861748022011997974767639400464202572845631692824390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_79de871b3b574209
  have hBridge2 : q11EdgeS002G038082P08AtanP2 = N3.frac (100250247955829794239720032294873719650625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e0c7b376b57c9a7
  have hBridge3 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge10 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100250247955829794239720032294873719650625 : Int) * (316623195542951013025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (31741553861748022011997974767639400464202572845631692824390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08AtanP2 * (q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (31741553861748022011997974767639400464202572845631692824390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31741553861748022011997974767639400464202572845631692824390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (31741553861748022011997974767639400464202572845631692824390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P08AtanP2 * (q11EdgeS002G038082P08AtanDown ^ 2)) = q11EdgeS002G038082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08AtanDown ^ 2) 2 q11EdgeS002G038082P08AtanP2 q11EdgeS002G038082P08AtanP3 q11EdgeS002G038082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c359bb714759ee41 : q11EdgeS002G038082P08AtanP4 = N3.frac (10050112215205355838592816453163668687198503211546590550664218180595388272062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanP4_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP4 = N3.frac (10050112215205355838592816453163668687198503211546590550664218180595388272062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c359bb714759ee41
  have hBridge2 : q11EdgeS002G038082P08AtanP3 = N3.frac (31741553861748022011997974767639400464202572845631692824390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_79de871b3b574209
  have hBridge3 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge10 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31741553861748022011997974767639400464202572845631692824390625 : Int) * (316623195542951013025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (10050112215205355838592816453163668687198503211546590550664218180595388272062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08AtanP3 * (q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (10050112215205355838592816453163668687198503211546590550664218180595388272062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10050112215205355838592816453163668687198503211546590550664218180595388272062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (10050112215205355838592816453163668687198503211546590550664218180595388272062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P08AtanP3 * (q11EdgeS002G038082P08AtanDown ^ 2)) = q11EdgeS002G038082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08AtanDown ^ 2) 3 q11EdgeS002G038082P08AtanP3 q11EdgeS002G038082P08AtanP4 q11EdgeS002G038082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aac0ce3929d5f87d : q11EdgeS002G038082P08AtanP5 = N3.frac (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanP5_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP5 = N3.frac (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aac0ce3929d5f87d
  have hBridge2 : q11EdgeS002G038082P08AtanP4 = N3.frac (10050112215205355838592816453163668687198503211546590550664218180595388272062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c359bb714759ee41
  have hBridge3 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge10 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10050112215205355838592816453163668687198503211546590550664218180595388272062890625 : Int) * (316623195542951013025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08AtanP4 * (q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P08AtanP4 * (q11EdgeS002G038082P08AtanDown ^ 2)) = q11EdgeS002G038082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08AtanDown ^ 2) 4 q11EdgeS002G038082P08AtanP4 q11EdgeS002G038082P08AtanP5 q11EdgeS002G038082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e4268f549d13d8c4 : q11EdgeS002G038082P08AtanP6 = N3.frac (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanP6_exact : (q11EdgeS002G038082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P08AtanP6 = N3.frac (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e4268f549d13d8c4
  have hBridge2 : q11EdgeS002G038082P08AtanP5 = N3.frac (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aac0ce3929d5f87d
  have hBridge3 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17793908945 : Int) * (-17793908945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (316623195542951013025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P08AtanDown ^ 2) = (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanDown) := pow_two q11EdgeS002G038082P08AtanDown
  have hBridge10 : (q11EdgeS002G038082P08AtanDown ^ 2) = N3.frac (316623195542951013025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3182098645143565954987836610418816721395347065897541559481051348985228684739970130582797646353525390625 : Int) * (316623195542951013025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P08AtanP5 * (q11EdgeS002G038082P08AtanDown ^ 2)) = N3.frac (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P08AtanP5 * (q11EdgeS002G038082P08AtanDown ^ 2)) = q11EdgeS002G038082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P08AtanDown ^ 2) 5 q11EdgeS002G038082P08AtanP5 q11EdgeS002G038082P08AtanP6 q11EdgeS002G038082P08AtanP5_exact hBridge19
def q11EdgeS002G038082P08AtanSeries : QI := ⟨((-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805 : Rat) / (9009 * 2 ^ 494)), ((-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G038082P08AtanShifted : QI := ⟨((39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G038082P08AtanPositive : QI := ⟨((305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G038082P08AtanValue : QI := ⟨((764414201327 : Rat) / 549755813888), ((47775887583 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_34b8ad597f570a64 : q11EdgeS002G038082P08AtanSeries.lo = N3.frac (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4143025a7523893 : q11EdgeS002G038082P08AtanSeries.hi = N3.frac (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanSeries_exact : atser q11EdgeS002G038082P08AtanRatio = q11EdgeS002G038082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P08AtanRatio q11EdgeS002G038082P08AtanDown q11EdgeS002G038082P08AtanUp q11EdgeS002G038082P08AtanH0 q11EdgeS002G038082P08AtanP6 q11EdgeS002G038082P08AtanSeries
    q11EdgeS002G038082P08AtanDown_exact q11EdgeS002G038082P08AtanUp_exact q11EdgeS002G038082P08AtanH0_exact q11EdgeS002G038082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P08AtanDown = N3.frac (-17793908945) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G038082P08AtanUp = N3.frac (-71175635779) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P08AtanH0 = N3.frac (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e769e805aeb8b716
  have hBridge7 : q11EdgeS002G038082P08AtanP6 = N3.frac (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e4268f549d13d8c4
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17793908945 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17793908944 rfl
  have hBridge11 : q11EdgeS002G038082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-17793908945 : Int) * (1704221549481174693560169388911290280235731132202728643874654468044949559224988702787445135222720754729887597773780193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-30324763073574834488847931985063791928978132901917110769648933597729244623967333746053466425336305404825297984871429462686526385 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanH0) = N3.frac (-30324763073574834488847931985063791928978132901917110769648933597729244623967333746053466425336305404825297984871429462686526385) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G038082P08AtanDown) = N3.frac (17793908945) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17793908945) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17793908945 : Int) * (1007526241558250769287654145550323477627698454541768032158704640652038237191589807090547743935104824419542854994902587890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) = N3.frac (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) / (13 : Rat)) = N3.frac (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-30324763073574834488847931985063791928978132901917110769648933597729244623967333746053466425336305404825297984871429462686526385 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanH0) - (((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) / (13 : Rat))) = N3.frac (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-30324763073574834488847931985063791928978132901917110769648933597729244623967333746053466425336305404825297984871429462686526385 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (17927830201985589102180720378574232876203010910033442063543822164911313821245461547159321925756431234751558040304635088070640869140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-29786566105839467317438057794271209195223979949015006175033628743945235214813980824078378992027900809923546259661157024130929048216577558445277298290555 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanH0) + (((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) / (13 : Rat))) = N3.frac (-29786566105839467317438057794271209195223979949015006175033628743945235214813980824078378992027900809923546259661157024130929048216577558445277298290555) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-71175635779 : Int) * 274877906944 - (-17793908945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G038082P08AtanUp - q11EdgeS002G038082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-29786566105839467317438057794271209195223979949015006175033628743945235214813980824078378992027900809923546259661157024130929048216577558445277298290555 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanH0) + (((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P08AtanUp - q11EdgeS002G038082P08AtanDown)) = N3.frac (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G038082P08AtanSeries.lo = N3.frac (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34b8ad597f570a64
  have hBridge53 : q11EdgeS002G038082P08AtanSeries.hi = N3.frac (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4143025a7523893
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanH0) - (((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) / (13 : Rat))) = q11EdgeS002G038082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G038082P08AtanDown * q11EdgeS002G038082P08AtanH0) + (((-q11EdgeS002G038082P08AtanDown) * q11EdgeS002G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P08AtanUp - q11EdgeS002G038082P08AtanDown)) = q11EdgeS002G038082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_138cdb817510aa1d : q11EdgeS002G038082P08AtanShifted.lo = N3.frac (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4ff986716d69214 : q11EdgeS002G038082P08AtanShifted.hi = N3.frac (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanShifted_exact : atanS q11EdgeS002G038082P08AtanReduced = q11EdgeS002G038082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P08AtanReduced q11EdgeS002G038082P08AtanRatio q11EdgeS002G038082P08AtanIndex q11EdgeS002G038082P08AtanSeries q11EdgeS002G038082P08AtanShifted
    q11EdgeS002G038082P08AtanIndex_exact q11EdgeS002G038082P08AtanRatio_exact q11EdgeS002G038082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G038082P08AtanSeries.lo = N3.frac (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34b8ad597f570a64
  have hBridge9 : q11EdgeS002G038082P08AtanSeries.hi = N3.frac (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4143025a7523893
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-29786566105839492165410717746297704817702424652901772592406750050295935286551501391159335238237605172743735358074848389790372910440809624353521927196805 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G038082P08AtanSeries.lo) = N3.frac (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-29786566105420389553138593955745842271367145846615521053853977646020374721731204545895108470988178878667207318084394812473274520408371911976657174392699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G038082P08AtanSeries.hi) = N3.frac (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G038082P08AtanShifted.lo = N3.frac (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_138cdb817510aa1d
  have hBridge21 : q11EdgeS002G038082P08AtanShifted.hi = N3.frac (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4ff986716d69214
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G038082P08AtanSeries.lo) = q11EdgeS002G038082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G038082P08AtanSeries.hi) = q11EdgeS002G038082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G038082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_567a2120fa7f816e : q11EdgeS002G038082P08AtanPositive.lo = N3.frac (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a71d0df468add502 : q11EdgeS002G038082P08AtanPositive.hi = N3.frac (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P08AtanPositive_exact : atanP q11EdgeS002G038082P08AtanMagnitude = q11EdgeS002G038082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P08AtanMagnitude q11EdgeS002G038082P08AtanReduced q11EdgeS002G038082P08AtanShifted q11EdgeS002G038082P08AtanPositive
    q11EdgeS002G038082P08AtanReduced_exact q11EdgeS002G038082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P08AtanMagnitude = N3.frac (1430961721991864779559) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (1430961721991864779559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170075023466864779558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P08AtanShifted.lo = N3.frac (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_138cdb817510aa1d
  have hBridge24 : q11EdgeS002G038082P08AtanShifted.hi = N3.frac (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4ff986716d69214
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (39622743890271298728984301074062906144940113862129295937043708544286508864743039258235017156198528744915902112404953182654798134060186402051479839187529740855406343497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P08AtanShifted.hi) = N3.frac (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (39622743890071455029913520539256119017837533973727670035642539763816317791881122373698969490069187701750691067535253331590123777207070910843318271232016837135006059191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P08AtanShifted.lo) = N3.frac (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P08AtanPositive.lo = N3.frac (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_567a2120fa7f816e
  have hBridge46 : q11EdgeS002G038082P08AtanPositive.hi = N3.frac (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a71d0df468add502
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P08AtanShifted.hi) = q11EdgeS002G038082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P08AtanShifted.lo) = q11EdgeS002G038082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P08AtanValue_exact : atanI q11EdgeS002G038082P08AtanArgument = q11EdgeS002G038082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P08AtanArgument q11EdgeS002G038082P08AtanMagnitude q11EdgeS002G038082P08AtanPositive q11EdgeS002G038082P08AtanValue
    q11EdgeS002G038082P08AtanMagnitude_exact q11EdgeS002G038082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P08AtanArgument = N3.frac (1430961721991864779559) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (1430961721991864779559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430961721991864779559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P08AtanPositive.lo = N3.frac (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_567a2120fa7f816e
  have hBridge10 : q11EdgeS002G038082P08AtanPositive.hi = N3.frac (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a71d0df468add502
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1528828402654 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84665606181373133681435228762338421141623533222393802611790632706749303781313069451713349776769911010575034466500923680148681527481907968782700846517645503177601056768 rfl
  have hInt13 : (305508608332595965571197693183288826957402861485090507364764266132093308176783720196501185019715033902883900101470297252373117335641880010622466958341555897421601589943 : Int) * 1099511627776 < ((1528828402654 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 135051836707664163291352345012713416737197721990643112217038625490633305554837465483160382117753519990822471959067453395359840448257999549376425681482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P08AtanPositive.lo) = N3.frac (1528828402654) 1099511627776 := root129_rdn_cert (1528828402654 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1528828402656 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84678635366336257581442567461190714976719073328575319563822679076632397505904667921563016747154410770291314906192385463595602548364230192322273927581535917718963748863 rfl
  have hInt17 : (305508608332795809271367060932540800569369379242367392455559541188628683823789783372024145732525127620723479805812614258444779224622837387208171136175768338732797506889 : Int) * 1099511627776 ≤ (1528828402656 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 135038807522701039391345006313861122902102181884461595265006579120750211830245867013310715147369020231106191519375991611912919427375677325836852600418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS002G038082P08AtanPositive.hi) = N3.frac (1528828402656) 1099511627776 := root129_rup_cert (1528828402656 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P08AtanValue.lo = N3.frac (764414201327) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G038082P08AtanValue.hi = N3.frac (47775887583) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1528828402654 : Int) * 549755813888 = (764414201327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P08AtanPositive.lo) = q11EdgeS002G038082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1528828402656 : Int) * 34359738368 = (47775887583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P08AtanPositive.hi) = q11EdgeS002G038082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P08 : EV := ⟨⟨((-188251625473 : Rat) / 274877906944), ((-94125812733 : Rat) / 137438953472)⟩, ⟨((157538429965 : Rat) / 1099511627776), ((39384607497 : Rat) / 274877906944)⟩, ⟨((764414201327 : Rat) / 549755813888), ((47775887583 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G038082P08AtU_exact : edge q11EdgeS002G038082P08U q11EdgeS002G038082Y = q11EdgeS002G038082P08 := by
  refine q11Edge082_exact q11EdgeS002G038082P08U q11EdgeS002G038082Y q11EdgeS002G038082P08LogArgument q11EdgeS002G038082P08AtanArgument q11EdgeS002G038082P08LogValue q11EdgeS002G038082P08AtanValue q11EdgeS002G038082P08
    q11EdgeS002G038082P08LogArgument_exact q11EdgeS002G038082P08AtanArgument_exact q11EdgeS002G038082P08LogValue_exact q11EdgeS002G038082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P08U = N3.frac (1430961721991864779559) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (1430961721991864779559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430961721991864779559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P08LogValue.lo = N3.frac (157538429965) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G038082P08LogValue.hi = N3.frac (39384607497) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157538429965 : Int) * (1099511627776 : Int) = (157538429965 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) = N3.frac (157538429965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39384607497 : Int) * (274877906944 : Int) = (39384607497 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) = N3.frac (39384607497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P08AtanValue.lo = N3.frac (764414201327) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G038082P08AtanValue.hi = N3.frac (47775887583) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157538429965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941973197811 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941973197811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1430961721991864779559 : Int) * (-941973197811 : Int) * (1385805765056940993570490286080000 : Int) = (-1347927589209812030928293816345349 : Int) * 1260383001005667205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1347927589209812030928293816345349) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (764414201327 : Int) * (2165321507901470302453891072 : Int) = (623204679030705324820859375 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.lo) = N3.frac (623204679030705324820859375) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1347927589209812030928293816345349 : Int) * 2165321507901470302453891072 + (623204679030705324820859375 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (-949076594630160623042943816345349 : Int) * 1385805765056940993570490286080000 * 2165321507901470302453891072 := rfl
  have hBridge57 : ((q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.lo)) = N3.frac (-949076594630160623042943816345349) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39384607497 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235493299447 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) - (1 : Rat)) = N3.frac (-235493299447) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346451441264235248392622571520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1430961721991864779559 : Int) * (-235493299447 : Int) * (346451441264235248392622571520000 : Int) = (-336981897294224977830620231603873 : Int) * 1260383001005667205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) - (1 : Rat))) = N3.frac (-336981897294224977830620231603873) (346451441264235248392622571520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135332594243841893903368192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (47775887583 : Int) * (135332594243841893903368192 : Int) = (38950292439470037234609375 : Int) * 252076600201133441 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.hi) = N3.frac (38950292439470037234609375) (135332594243841893903368192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346451441264235248392622571520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135332594243841893903368192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346451441264235248392622571520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-336981897294224977830620231603873 : Int) * 135332594243841893903368192 + (38950292439470037234609375 : Int) * 346451441264235248392622571520000) * (346451441264235248392622571520000 : Int) = (-237269148649181682510020231603873 : Int) * 346451441264235248392622571520000 * 135332594243841893903368192 := rfl
  have hBridge77 : ((q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.hi)) = N3.frac (-237269148649181682510020231603873) (346451441264235248392622571520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-753006501892 : Int) * 1385805765056940993570490286080000 ≤ (-949076594630160623042943816345349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383138416484263579678866906546176 rfl
  have hInt80 : (-949076594630160623042943816345349 : Int) * 1099511627776 < ((-753006501892 : Int)+1) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2667348572677413891623379533823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.lo))) = N3.frac (-753006501892) 1099511627776 := root129_rdn_cert (-753006501892 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346451441264235248392622571520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-753006501864 : Int)-1) * 346451441264235248392622571520000 < (-237269148649181682510020231603873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181834219603312372049054428823551 rfl
  have hInt84 : (-237269148649181682510020231603873 : Int) * 1099511627776 ≤ (-753006501864 : Int) * 346451441264235248392622571520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164617221660922876343568142696448 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.hi))) = N3.frac (-753006501864) 1099511627776 := root129_rup_cert (-753006501864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P08.g.lo = N3.frac (-188251625473) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-753006501892 : Int) * 274877906944 = (-188251625473 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.lo))) = q11EdgeS002G038082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P08.g.hi = N3.frac (-94125812733) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-753006501864 : Int) * 137438953472 = (-94125812733 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P08AtanValue.hi))) = q11EdgeS002G038082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P08.l.lo = N3.frac (157538429965) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157538429965 : Int) * 1099511627776 = (157538429965 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.lo) = q11EdgeS002G038082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P08.l.hi = N3.frac (39384607497) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39384607497 : Int) * 274877906944 = (39384607497 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P08LogValue.hi) = q11EdgeS002G038082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P08.a.lo = N3.frac (764414201327) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (764414201327 : Int) * 549755813888 = (764414201327 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G038082P08AtanValue.lo = q11EdgeS002G038082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P08.a.hi = N3.frac (47775887583) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (47775887583 : Int) * 34359738368 = (47775887583 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G038082P08AtanValue.hi = q11EdgeS002G038082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P08_exact : edge (q11EdgeS002G038082X - pinnedEdge 8) q11EdgeS002G038082Y = q11EdgeS002G038082P08 := by
  rw [q11EdgeS002G038082P08U_exact]
  exact q11EdgeS002G038082P08AtU_exact

end Li2Lean.P0.Q11Data
end
