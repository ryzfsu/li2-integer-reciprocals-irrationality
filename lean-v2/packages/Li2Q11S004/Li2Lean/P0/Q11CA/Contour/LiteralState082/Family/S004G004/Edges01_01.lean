/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G004.Coordinates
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
def q11EdgeS004G004082P01U : Rat := ((310970573599418206687 : Rat) / 168503763138960002500)
def q11EdgeS004G004082P01LogArgument : Rat := ((106743316281785574057956392309859051515969 : Rat) / 28393518191990735674788697294800006250000)
def q11EdgeS004G004082P01AtanArgument : Rat := ((310970573599418206687 : Rat) / 100202887368750000000)
theorem q11EdgeS004G004082P01U_exact : q11EdgeS004G004082X - pinnedEdge 1 = q11EdgeS004G004082P01U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (12 : Int) * 337007526277920005000) * (168503763138960002500 : Int) = (310970573599418206687 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 1) = N3.frac (310970573599418206687) (168503763138960002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P01U = N3.frac (310970573599418206687) (168503763138960002500) := rfl
  have hInt9 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (310970573599418206687 : Int) * 168503763138960002500 = (310970573599418206687 : Int) * 168503763138960002500 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 1) = q11EdgeS004G004082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P01LogArgument_exact : q11EdgeS004G004082P01U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P01LogArgument := by
  have hBridge1 : q11EdgeS004G004082P01U = N3.frac (310970573599418206687) (168503763138960002500) := rfl
  have hInt2 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310970573599418206687 : Int) * (310970573599418206687 : Int) * (28393518191990735674788697294800006250000 : Int) = (96702697644751175759479829809859051515969 : Int) * 168503763138960002500 * 168503763138960002500 := rfl
  have hBridge6 : (q11EdgeS004G004082P01U * q11EdgeS004G004082P01U) = N3.frac (96702697644751175759479829809859051515969) (28393518191990735674788697294800006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01U ^ 2) = (q11EdgeS004G004082P01U * q11EdgeS004G004082P01U) := pow_two q11EdgeS004G004082P01U
  have hBridge8 : (q11EdgeS004G004082P01U ^ 2) = N3.frac (96702697644751175759479829809859051515969) (28393518191990735674788697294800006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt10 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40081154947500000 : Int) * (40081154947500000 : Int) * (4542962910718517707966191567168001 : Int) = (1606498981925503727756250000000000 : Int) * 67401505255584001 * 67401505255584001 := rfl
  have hBridge14 : (q11EdgeS004G004082Y * q11EdgeS004G004082Y) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G004082Y ^ 2) = (q11EdgeS004G004082Y * q11EdgeS004G004082Y) := pow_two q11EdgeS004G004082Y
  have hBridge16 : (q11EdgeS004G004082Y ^ 2) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := hBridge15.trans hBridge14
  have hInt17 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((96702697644751175759479829809859051515969 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 28393518191990735674788697294800006250000) * (28393518191990735674788697294800006250000 : Int) = (106743316281785574057956392309859051515969 : Int) * 28393518191990735674788697294800006250000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P01U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (106743316281785574057956392309859051515969) (28393518191990735674788697294800006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P01LogArgument = N3.frac (106743316281785574057956392309859051515969) (28393518191990735674788697294800006250000) := rfl
  have hInt23 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106743316281785574057956392309859051515969 : Int) * 28393518191990735674788697294800006250000 = (106743316281785574057956392309859051515969 : Int) * 28393518191990735674788697294800006250000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P01U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P01AtanArgument_exact : q11EdgeS004G004082P01U / q11EdgeS004G004082Y = q11EdgeS004G004082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P01U = N3.frac (310970573599418206687) (168503763138960002500) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (310970573599418206687 : Int) * 67401505255584001 * (100202887368750000000 : Int) = (310970573599418206687 : Int) * 168503763138960002500 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P01U / q11EdgeS004G004082Y) = N3.frac (310970573599418206687) (100202887368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P01AtanArgument = N3.frac (310970573599418206687) (100202887368750000000) := rfl
  have hInt10 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310970573599418206687 : Int) * 100202887368750000000 = (310970573599418206687 : Int) * 100202887368750000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P01U / q11EdgeS004G004082Y) = q11EdgeS004G004082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P01LogK : Int := 2
def q11EdgeS004G004082P01LogDown : Rat := ((516691506163 : Rat) / 549755813888)
def q11EdgeS004G004082P01LogUp : Rat := ((1033383012327 : Rat) / 1099511627776)
def q11EdgeS004G004082P01LogY : Rat := ((-33064307725 : Rat) / 1066447320051)
theorem q11EdgeS004G004082P01LogK_exact : logRed q11EdgeS004G004082P01LogArgument = q11EdgeS004G004082P01LogK := by
  have hBridge1 : q11EdgeS004G004082P01LogArgument = N3.frac (106743316281785574057956392309859051515969) (28393518191990735674788697294800006250000) := rfl
  have hInt2 : (28393518191990735674788697294800006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3474872321780121140514142026102710260129 : Int) * 106743316281785574057956392309859051515969 + (-13063523610372005925113032683327194174046 : Int) * 28393518191990735674788697294800006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P01LogArgument.num = (106743316281785574057956392309859051515969 : Int) ∧ q11EdgeS004G004082P01LogArgument.den = (28393518191990735674788697294800006250000 : Nat) := N3.canonical hInt2 (3474872321780121140514142026102710260129) (-13063523610372005925113032683327194174046) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 106743316281785574057956392309859051515969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (106743316281785574057956392309859051515969 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 106743316281785574057956392309859051515969 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28393518191990735674788697294800006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28393518191990735674788697294800006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28393518191990735674788697294800006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106743316281785574057956392309859051515969 : Int) * 1 * (113574072767962942699154789179200025000000 : Int) = (106743316281785574057956392309859051515969 : Int) * 28393518191990735674788697294800006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P01LogArgument / pow2z (2 : Int)) = N3.frac (106743316281785574057956392309859051515969) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (106743316281785574057956392309859051515969 : Int) * 3 ≤ (4 : Int) * 113574072767962942699154789179200025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134066342226495048622749979787222945452093 rfl
  have hBridge42 : (q11EdgeS004G004082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt45 : (2 : Int) * 113574072767962942699154789179200025000000 ≤ (106743316281785574057956392309859051515969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93081803309430836775559598571177104547907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 106743316281785574057956392309859051515969 : Int) - (Nat.log2 28393518191990735674788697294800006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G004082P01LogDown_exact : rdn (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK) = q11EdgeS004G004082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogArgument = N3.frac (106743316281785574057956392309859051515969) (28393518191990735674788697294800006250000) := rfl
  have hInt10 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106743316281785574057956392309859051515969 : Int) * 1 * (113574072767962942699154789179200025000000 : Int) = (106743316281785574057956392309859051515969 : Int) * 28393518191990735674788697294800006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK) = N3.frac (106743316281785574057956392309859051515969) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113574072767962942699154789179200025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1033383012326 : Int) * 113574072767962942699154789179200025000000 ≤ (106743316281785574057956392309859051515969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104589879066325456486383448056007497954944 rfl
  have hInt18 : (106743316281785574057956392309859051515969 : Int) * 1099511627776 < ((1033383012326 : Int)+1) * 113574072767962942699154789179200025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8984193701637486212771341123192527045055 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK)) = N3.frac (1033383012326) 1099511627776 := root129_rdn_cert (1033383012326 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P01LogDown = N3.frac (516691506163) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033383012326 : Int) * 549755813888 = (516691506163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK)) = q11EdgeS004G004082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P01LogUp_exact : rup (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK) = q11EdgeS004G004082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogArgument = N3.frac (106743316281785574057956392309859051515969) (28393518191990735674788697294800006250000) := rfl
  have hInt10 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106743316281785574057956392309859051515969 : Int) * 1 * (113574072767962942699154789179200025000000 : Int) = (106743316281785574057956392309859051515969 : Int) * 28393518191990735674788697294800006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK) = N3.frac (106743316281785574057956392309859051515969) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113574072767962942699154789179200025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1033383012327 : Int)-1) * 113574072767962942699154789179200025000000 < (106743316281785574057956392309859051515969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104589879066325456486383448056007497954943 rfl
  have hInt18 : (106743316281785574057956392309859051515969 : Int) * 1099511627776 ≤ (1033383012327 : Int) * 113574072767962942699154789179200025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8984193701637486212771341123192527045056 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK)) = N3.frac (1033383012327) 1099511627776 := root129_rup_cert (1033383012327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P01LogUp = N3.frac (1033383012327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033383012327 : Int) * 1099511627776 = (1033383012327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P01LogArgument / pow2z q11EdgeS004G004082P01LogK)) = q11EdgeS004G004082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P01LogY_exact : logCoordinate q11EdgeS004G004082P01LogDown = q11EdgeS004G004082P01LogY := by
  have hBridge1 : q11EdgeS004G004082P01LogDown = N3.frac (516691506163) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((516691506163 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-33064307725 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P01LogDown - (1 : Rat)) = N3.frac (-33064307725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((516691506163 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1066447320051 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P01LogDown + (1 : Rat)) = N3.frac (1066447320051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-33064307725 : Int) * 549755813888 * (1066447320051 : Int) = (-33064307725 : Int) * 549755813888 * (1066447320051 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P01LogDown - (1 : Rat)) / (q11EdgeS004G004082P01LogDown + (1 : Rat))) = N3.frac (-33064307725) (1066447320051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P01LogDown = ((q11EdgeS004G004082P01LogDown - (1 : Rat)) / (q11EdgeS004G004082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P01LogDown = N3.frac (-33064307725) (1066447320051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt23 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-33064307725 : Int) * 1066447320051 = (-33064307725 : Int) * 1066447320051 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P01LogDown = q11EdgeS004G004082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P01LogH0 : Rat := ((48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484 : Rat) / 48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359)
def q11EdgeS004G004082P01LogH1 : Rat := ((14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653 : Rat) / 42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959)
def q11EdgeS004G004082P01LogH2 : Rat := ((37783677575539396621863679687574608493910386993390230019807977780498449184 : Rat) / 188788666136784425652108512381846778664773816316841733826419233561726667795)
def q11EdgeS004G004082P01LogH3 : Rat := ((4746285859038598701516415413455071538841106388237 : Rat) / 33199160296948113436584192945662422070203493160159)
def q11EdgeS004G004082P01LogH4 : Rat := ((463712888403391175746268 : Rat) / 4170136250294520097689537)
def q11EdgeS004G004082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P01LogP1 : Rat := ((1093248445333494675625 : Rat) / 1137309886443960026642601)
def q11EdgeS004G004082P01LogP2 : Rat := ((1195192163224103096196840004920223969140625 : Rat) / 1293473777803173250776007517363470989748188045201)
def q11EdgeS004G004082P01LogP3 : Rat := ((1306641974319527119220845065540550531905609764169027744384765625 : Rat) / 1471080515351566953133313083494909963621614153118247276569500521260207801)
def q11EdgeS004G004082P01LogP4 : Rat := ((1428484307032311097607218756216076381320558526376388840129885156505925952301025390625 : Rat) / 1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401)
def q11EdgeS004G004082P01LogP5 : Rat := ((1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625 : Rat) / 1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001)
def q11EdgeS004G004082P01LogP6 : Rat := ((1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625 : Rat) / 2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601)
theorem q11EdgeS004G004082P01LogH6_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 6 0 = q11EdgeS004G004082P01LogH6 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P01LogH5_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 5 1 = q11EdgeS004G004082P01LogH5 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1093248445333494675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1137309886443960026642601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH6)) = q11EdgeS004G004082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 5 0 q11EdgeS004G004082P01LogH6 q11EdgeS004G004082P01LogH5 q11EdgeS004G004082P01LogH6_exact hBridge32
theorem q11EdgeS004G004082P01LogH4_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 4 2 = q11EdgeS004G004082P01LogH4 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH4 = N3.frac (463712888403391175746268) (4170136250294520097689537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12510408750883560293068611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1093248445333494675625 : Int) * (1 : Int) * (12510408750883560293068611 : Int) = (1093248445333494675625 : Int) * 1137309886443960026642601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH5) = N3.frac (1093248445333494675625) (12510408750883560293068611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12510408750883560293068611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4170136250294520097689537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12510408750883560293068611 + (1093248445333494675625 : Int) * 9) * (4170136250294520097689537 : Int) = (463712888403391175746268 : Int) * 9 * 12510408750883560293068611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH5)) = N3.frac (463712888403391175746268) (4170136250294520097689537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4170136250294520097689537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4170136250294520097689537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (463712888403391175746268 : Int) * 4170136250294520097689537 = (463712888403391175746268 : Int) * 4170136250294520097689537 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH5)) = q11EdgeS004G004082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 4 1 q11EdgeS004G004082P01LogH5 q11EdgeS004G004082P01LogH4 q11EdgeS004G004082P01LogH5_exact hBridge32
theorem q11EdgeS004G004082P01LogH3_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 3 3 = q11EdgeS004G004082P01LogH3 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH3 = N3.frac (4746285859038598701516415413455071538841106388237) (33199160296948113436584192945662422070203493160159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P01LogH4 = N3.frac (463712888403391175746268) (4170136250294520097689537) := rfl
  have hInt19 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4170136250294520097689537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4742737185278301919512027563666060295743356165737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1093248445333494675625 : Int) * (463712888403391175746268 : Int) * (4742737185278301919512027563666060295743356165737 : Int) = (506953394328111714912549969858749013964317500 : Int) * 1137309886443960026642601 * 4170136250294520097689537 := rfl
  have hBridge23 : ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH4) = N3.frac (506953394328111714912549969858749013964317500) (4742737185278301919512027563666060295743356165737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4742737185278301919512027563666060295743356165737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33199160296948113436584192945662422070203493160159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4742737185278301919512027563666060295743356165737 + (506953394328111714912549969858749013964317500 : Int) * 7) * (33199160296948113436584192945662422070203493160159 : Int) = (4746285859038598701516415413455071538841106388237 : Int) * 7 * 4742737185278301919512027563666060295743356165737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH4)) = N3.frac (4746285859038598701516415413455071538841106388237) (33199160296948113436584192945662422070203493160159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33199160296948113436584192945662422070203493160159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33199160296948113436584192945662422070203493160159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4746285859038598701516415413455071538841106388237 : Int) * 33199160296948113436584192945662422070203493160159 = (4746285859038598701516415413455071538841106388237 : Int) * 33199160296948113436584192945662422070203493160159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH4)) = q11EdgeS004G004082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 3 2 q11EdgeS004G004082P01LogH4 q11EdgeS004G004082P01LogH3 q11EdgeS004G004082P01LogH4_exact hBridge32
theorem q11EdgeS004G004082P01LogH2_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 2 4 = q11EdgeS004G004082P01LogH2 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH2 = N3.frac (37783677575539396621863679687574608493910386993390230019807977780498449184) (188788666136784425652108512381846778664773816316841733826419233561726667795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P01LogH3 = N3.frac (4746285859038598701516415413455071538841106388237) (33199160296948113436584192945662422070203493160159) := rfl
  have hInt19 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33199160296948113436584192945662422070203493160159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37757733227356885130421702476369355732954763263368346765283846712345333559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1093248445333494675625 : Int) * (4746285859038598701516415413455071538841106388237 : Int) * (37757733227356885130421702476369355732954763263368346765283846712345333559 : Int) = (5188869636502298288395442241050552191124746004376650904826213630623125 : Int) * 1137309886443960026642601 * 33199160296948113436584192945662422070203493160159 := rfl
  have hBridge23 : ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH3) = N3.frac (5188869636502298288395442241050552191124746004376650904826213630623125) (37757733227356885130421702476369355732954763263368346765283846712345333559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37757733227356885130421702476369355732954763263368346765283846712345333559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188788666136784425652108512381846778664773816316841733826419233561726667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37757733227356885130421702476369355732954763263368346765283846712345333559 + (5188869636502298288395442241050552191124746004376650904826213630623125 : Int) * 5) * (188788666136784425652108512381846778664773816316841733826419233561726667795 : Int) = (37783677575539396621863679687574608493910386993390230019807977780498449184 : Int) * 5 * 37757733227356885130421702476369355732954763263368346765283846712345333559 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH3)) = N3.frac (37783677575539396621863679687574608493910386993390230019807977780498449184) (188788666136784425652108512381846778664773816316841733826419233561726667795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188788666136784425652108512381846778664773816316841733826419233561726667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188788666136784425652108512381846778664773816316841733826419233561726667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37783677575539396621863679687574608493910386993390230019807977780498449184 : Int) * 188788666136784425652108512381846778664773816316841733826419233561726667795 = (37783677575539396621863679687574608493910386993390230019807977780498449184 : Int) * 188788666136784425652108512381846778664773816316841733826419233561726667795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH3)) = q11EdgeS004G004082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 2 3 q11EdgeS004G004082P01LogH3 q11EdgeS004G004082P01LogH2 q11EdgeS004G004082P01LogH3_exact hBridge32
theorem q11EdgeS004G004082P01LogH1_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 1 5 = q11EdgeS004G004082P01LogH1 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH1 = N3.frac (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653) (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P01LogH2 = N3.frac (37783677575539396621863679687574608493910386993390230019807977780498449184) (188788666136784425652108512381846778664773816316841733826419233561726667795) := rfl
  have hInt19 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188788666136784425652108512381846778664773816316841733826419233561726667795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1093248445333494675625 : Int) * (37783677575539396621863679687574608493910386993390230019807977780498449184 : Int) * (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) = (8261389353688094138012963666247135039565583590507021709105256937324895954002811328286725188000 : Int) * 1137309886443960026642601 * 188788666136784425652108512381846778664773816316841733826419233561726667795 := rfl
  have hBridge23 : ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH2) = N3.frac (8261389353688094138012963666247135039565583590507021709105256937324895954002811328286725188000) (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 + (8261389353688094138012963666247135039565583590507021709105256937324895954002811328286725188000 : Int) * 3) * (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) = (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653 : Int) * 3 * 42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH2)) = N3.frac (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653) (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653 : Int) * 42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 = (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653 : Int) * 42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH2)) = q11EdgeS004G004082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 1 4 q11EdgeS004G004082P01LogH2 q11EdgeS004G004082P01LogH1 q11EdgeS004G004082P01LogH2_exact hBridge32
theorem q11EdgeS004G004082P01LogH0_exact : hsum (q11EdgeS004G004082P01LogY ^ 2) 0 6 = q11EdgeS004G004082P01LogH0 := by
  have hBridge1 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt2 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge6 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge8 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P01LogH0 = N3.frac (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484) (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P01LogH1 = N3.frac (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653) (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959) := rfl
  have hInt19 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1093248445333494675625 : Int) * (14322342485749219880330208076579361743908748330271077873114025379389038757997095565672332133303653 : Int) * (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) = (15657878656079194255609178335334352206008316738319584657259329037320878474762421082966466744623771644902951016862558125 : Int) * 1137309886443960026642601 * 42942243289186595358576585338739343826607548240041712554214760367355141586129278263032136224346959 := rfl
  have hBridge23 : ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH1) = N3.frac (15657878656079194255609178335334352206008316738319584657259329037320878474762421082966466744623771644902951016862558125) (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 + (15657878656079194255609178335334352206008316738319584657259329037320878474762421082966466744623771644902951016862558125 : Int) * 1) * (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) = (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484 : Int) * 1 * 48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH1)) = N3.frac (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484) (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484 : Int) * 48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 = (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484 : Int) * 48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P01LogY ^ 2) * q11EdgeS004G004082P01LogH1)) = q11EdgeS004G004082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 0 5 q11EdgeS004G004082P01LogH1 q11EdgeS004G004082P01LogH0 q11EdgeS004G004082P01LogH1_exact hBridge32
theorem q11EdgeS004G004082P01LogP0_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P01LogP0 := by
  have hBridge1 : q11EdgeS004G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P01LogP1_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P01LogP1 := by
  have hBridge1 : q11EdgeS004G004082P01LogP1 = N3.frac (1093248445333494675625) (1137309886443960026642601) := rfl
  have hBridge2 : q11EdgeS004G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt4 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge8 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge10 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1093248445333494675625 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1 * 1137309886443960026642601 := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogP0 * (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1093248445333494675625 : Int) * 1137309886443960026642601 = (1093248445333494675625 : Int) * 1137309886443960026642601 := rfl
  have hBridge19 : (q11EdgeS004G004082P01LogP0 * (q11EdgeS004G004082P01LogY ^ 2)) = q11EdgeS004G004082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 0 q11EdgeS004G004082P01LogP0 q11EdgeS004G004082P01LogP1 q11EdgeS004G004082P01LogP0_exact hBridge19
theorem q11EdgeS004G004082P01LogP2_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P01LogP2 := by
  have hBridge1 : q11EdgeS004G004082P01LogP2 = N3.frac (1195192163224103096196840004920223969140625) (1293473777803173250776007517363470989748188045201) := rfl
  have hBridge2 : q11EdgeS004G004082P01LogP1 = N3.frac (1093248445333494675625) (1137309886443960026642601) := rfl
  have hBridge3 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt4 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge8 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge10 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge9.trans hBridge8
  have hInt11 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1293473777803173250776007517363470989748188045201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1093248445333494675625 : Int) * (1093248445333494675625 : Int) * (1293473777803173250776007517363470989748188045201 : Int) = (1195192163224103096196840004920223969140625 : Int) * 1137309886443960026642601 * 1137309886443960026642601 := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogP1 * (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1195192163224103096196840004920223969140625) (1293473777803173250776007517363470989748188045201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1293473777803173250776007517363470989748188045201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1293473777803173250776007517363470989748188045201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1195192163224103096196840004920223969140625 : Int) * 1293473777803173250776007517363470989748188045201 = (1195192163224103096196840004920223969140625 : Int) * 1293473777803173250776007517363470989748188045201 := rfl
  have hBridge19 : (q11EdgeS004G004082P01LogP1 * (q11EdgeS004G004082P01LogY ^ 2)) = q11EdgeS004G004082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 1 q11EdgeS004G004082P01LogP1 q11EdgeS004G004082P01LogP2 q11EdgeS004G004082P01LogP1_exact hBridge19
theorem q11EdgeS004G004082P01LogP3_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P01LogP3 := by
  have hBridge1 : q11EdgeS004G004082P01LogP3 = N3.frac (1306641974319527119220845065540550531905609764169027744384765625) (1471080515351566953133313083494909963621614153118247276569500521260207801) := rfl
  have hBridge2 : q11EdgeS004G004082P01LogP2 = N3.frac (1195192163224103096196840004920223969140625) (1293473777803173250776007517363470989748188045201) := rfl
  have hBridge3 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt4 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge8 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge10 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge9.trans hBridge8
  have hInt11 : (1293473777803173250776007517363470989748188045201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1471080515351566953133313083494909963621614153118247276569500521260207801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195192163224103096196840004920223969140625 : Int) * (1093248445333494675625 : Int) * (1471080515351566953133313083494909963621614153118247276569500521260207801 : Int) = (1306641974319527119220845065540550531905609764169027744384765625 : Int) * 1293473777803173250776007517363470989748188045201 * 1137309886443960026642601 := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogP2 * (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1306641974319527119220845065540550531905609764169027744384765625) (1471080515351566953133313083494909963621614153118247276569500521260207801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1471080515351566953133313083494909963621614153118247276569500521260207801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1471080515351566953133313083494909963621614153118247276569500521260207801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1306641974319527119220845065540550531905609764169027744384765625 : Int) * 1471080515351566953133313083494909963621614153118247276569500521260207801 = (1306641974319527119220845065540550531905609764169027744384765625 : Int) * 1471080515351566953133313083494909963621614153118247276569500521260207801 := rfl
  have hBridge19 : (q11EdgeS004G004082P01LogP2 * (q11EdgeS004G004082P01LogY ^ 2)) = q11EdgeS004G004082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 2 q11EdgeS004G004082P01LogP2 q11EdgeS004G004082P01LogP3 q11EdgeS004G004082P01LogP2_exact hBridge19
theorem q11EdgeS004G004082P01LogP4_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P01LogP4 := by
  have hBridge1 : q11EdgeS004G004082P01LogP4 = N3.frac (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625) (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401) := rfl
  have hBridge2 : q11EdgeS004G004082P01LogP3 = N3.frac (1306641974319527119220845065540550531905609764169027744384765625) (1471080515351566953133313083494909963621614153118247276569500521260207801) := rfl
  have hBridge3 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt4 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge8 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge10 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge9.trans hBridge8
  have hInt11 : (1471080515351566953133313083494909963621614153118247276569500521260207801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1306641974319527119220845065540550531905609764169027744384765625 : Int) * (1093248445333494675625 : Int) * (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 : Int) = (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625 : Int) * 1471080515351566953133313083494909963621614153118247276569500521260207801 * 1137309886443960026642601 := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogP3 * (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625) (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625 : Int) * 1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 = (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625 : Int) * 1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 := rfl
  have hBridge19 : (q11EdgeS004G004082P01LogP3 * (q11EdgeS004G004082P01LogY ^ 2)) = q11EdgeS004G004082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 3 q11EdgeS004G004082P01LogP3 q11EdgeS004G004082P01LogP4 q11EdgeS004G004082P01LogP3_exact hBridge19
theorem q11EdgeS004G004082P01LogP5_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P01LogP5 := by
  have hBridge1 : q11EdgeS004G004082P01LogP5 = N3.frac (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625) (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001) := rfl
  have hBridge2 : q11EdgeS004G004082P01LogP4 = N3.frac (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625) (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401) := rfl
  have hBridge3 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt4 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge8 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge10 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge9.trans hBridge8
  have hInt11 : (1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1428484307032311097607218756216076381320558526376388840129885156505925952301025390625 : Int) * (1093248445333494675625 : Int) * (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 : Int) = (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625 : Int) * 1673074413864412806178308519691143265971722658702923865748627027299550970888153698559693619130401 * 1137309886443960026642601 := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogP4 * (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625) (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625 : Int) * 1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 = (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625 : Int) * 1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 := rfl
  have hBridge19 : (q11EdgeS004G004082P01LogP4 * (q11EdgeS004G004082P01LogY ^ 2)) = q11EdgeS004G004082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 4 q11EdgeS004G004082P01LogP4 q11EdgeS004G004082P01LogP5 q11EdgeS004G004082P01LogP4_exact hBridge19
theorem q11EdgeS004G004082P01LogP6_exact : (q11EdgeS004G004082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P01LogP6 := by
  have hBridge1 : q11EdgeS004G004082P01LogP6 = N3.frac (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625) (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601) := rfl
  have hBridge2 : q11EdgeS004G004082P01LogP5 = N3.frac (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625) (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001) := rfl
  have hBridge3 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hInt4 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge8 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge10 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge9.trans hBridge8
  have hInt11 : (1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1561688247846368582824478621898666720642624000691202059085072348276671213775686314059198513126373291015625 : Int) * (1093248445333494675625 : Int) * (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 : Int) = (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625 : Int) * 1902804071644430309405890919532103247733056285585618510300484466993509746110140236852952226716379976993610604697240813001 * 1137309886443960026642601 := rfl
  have hBridge15 : (q11EdgeS004G004082P01LogP5 * (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625) (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625 : Int) * 2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 = (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625 : Int) * 2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 := rfl
  have hBridge19 : (q11EdgeS004G004082P01LogP5 * (q11EdgeS004G004082P01LogY ^ 2)) = q11EdgeS004G004082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01LogY ^ 2) 5 q11EdgeS004G004082P01LogP5 q11EdgeS004G004082P01LogP6 q11EdgeS004G004082P01LogP5_exact hBridge19
def q11EdgeS004G004082P01LogPositive : QI := ⟨((91002877077 : Rat) / 68719476736), ((728023016617 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082P01LogPositive_exact : logPos q11EdgeS004G004082P01LogArgument q11EdgeS004G004082P01LogK = q11EdgeS004G004082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P01LogArgument q11EdgeS004G004082P01LogK q11EdgeS004G004082P01LogDown q11EdgeS004G004082P01LogUp q11EdgeS004G004082P01LogY q11EdgeS004G004082P01LogH0 q11EdgeS004G004082P01LogP6 q11EdgeS004G004082P01LogPositive
    q11EdgeS004G004082P01LogDown_exact q11EdgeS004G004082P01LogUp_exact q11EdgeS004G004082P01LogY_exact q11EdgeS004G004082P01LogH0_exact q11EdgeS004G004082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P01LogDown = N3.frac (516691506163) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G004082P01LogUp = N3.frac (1033383012327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P01LogY = N3.frac (-33064307725) (1066447320051) := rfl
  have hBridge7 : q11EdgeS004G004082P01LogH0 = N3.frac (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484) (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359) := rfl
  have hBridge8 : q11EdgeS004G004082P01LogP6 = N3.frac (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625) (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (516691506163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516691506162 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1066447320051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066447320050 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-33064307725 : Int) * 1 < (0 : Int) * 1066447320051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33064307724 rfl
  have hBridge16 : q11EdgeS004G004082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082P01LogY) = N3.frac (33064307725) (1066447320051) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-33064307725) (1066447320051))
  have hInt18 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-33064307725 : Int) * (48854295717529790469006809446325984377354452980102528015703027315204071028635028500308740285798376514480908471579376758484 : Int) * (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) = (-1615333467292554668922013222653759218116390154733153288361638527363987975663545869048353446316741968380209676341859929906227980488900 : Int) * 1066447320051 * 48838637838873711274751200267990650025148444663364208431045767986166750150160266079225773819053752742836005520562514200359 := rfl
  have hBridge22 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0) = N3.frac (-1615333467292554668922013222653759218116390154733153288361638527363987975663545869048353446316741968380209676341859929906227980488900) (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1615333467292554668922013222653759218116390154733153288361638527363987975663545869048353446316741968380209676341859929906227980488900 : Int) * (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) = (-3230666934585109337844026445307518436232780309466306576723277054727975951327091738096706892633483936760419352683719859812455960977800 : Int) * 1 * 52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) = N3.frac (-3230666934585109337844026445307518436232780309466306576723277054727975951327091738096706892633483936760419352683719859812455960977800) (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2307875058330569556082842897525309738047473743898904171403847037047525871709399746647190366171191047829611493168073982663484757051314523339541350148203355651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33064307725 : Int) * (1707313249053631767712614256689700784235640969096029958934905673951877521304717135845897951240643974074926667273044586181640625 : Int) * (2307875058330569556082842897525309738047473743898904171403847037047525871709399746647190366171191047829611493168073982663484757051314523339541350148203355651 : Int) = (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * 1066447320051 * 2164077882647031814068269471583301456462683379071464419893898136133847724205048883908051710507257321058991802608745269040048549543236741701255601 := rfl
  have hBridge32 : ((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) = N3.frac (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125) (2307875058330569556082842897525309738047473743898904171403847037047525871709399746647190366171191047829611493168073982663484757051314523339541350148203355651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1066447320051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-33064307725 : Int) * (-33064307725 : Int) * (1137309886443960026642601 : Int) = (1093248445333494675625 : Int) * 1066447320051 * 1066447320051 := rfl
  have hBridge37 : (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) = N3.frac (1093248445333494675625) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082P01LogY ^ 2) = (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogY) := pow_two q11EdgeS004G004082P01LogY
  have hBridge39 : (q11EdgeS004G004082P01LogY ^ 2) = N3.frac (1093248445333494675625) (1137309886443960026642601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1137309886443960026642601 - (1093248445333494675625 : Int) * 1) * (1137309886443960026642601 : Int) = (1136216637998626531966976 : Int) * 1 * 1137309886443960026642601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2)) = N3.frac (1136216637998626531966976) (1137309886443960026642601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2307875058330569556082842897525309738047473743898904171403847037047525871709399746647190366171191047829611493168073982663484757051314523339541350148203355651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1137309886443960026642601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2305656594524339233508654678867150824306934996538819511470548099706556487597870196737345439889585556079093452908299770273667703153219731722930504853960523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1136216637998626531966976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * 1137309886443960026642601 * (2305656594524339233508654678867150824306934996538819511470548099706556487597870196737345439889585556079093452908299770273667703153219731722930504853960523776 : Int) = (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * 2307875058330569556082842897525309738047473743898904171403847037047525871709399746647190366171191047829611493168073982663484757051314523339541350148203355651 * (1136216637998626531966976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))) = N3.frac (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125) (2305656594524339233508654678867150824306934996538819511470548099706556487597870196737345439889585556079093452908299770273667703153219731722930504853960523776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2305656594524339233508654678867150824306934996538819511470548099706556487597870196737345439889585556079093452908299770273667703153219731722930504853960523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * (1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 : Int) = (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * 1 * 2305656594524339233508654678867150824306934996538819511470548099706556487597870196737345439889585556079093452908299770273667703153219731722930504853960523776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2)))) = N3.frac (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125) (1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G004082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1033383012327 : Int) * 549755813888 - (516691506163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G004082P01LogUp - q11EdgeS004G004082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1033383012326 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (516691506163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1033383012326 : Int) = (1 : Int) * 1099511627776 * (516691506163 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082P01LogUp - q11EdgeS004G004082P01LogDown) / q11EdgeS004G004082P01LogDown) = N3.frac (1) (1033383012326) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3230666934585109337844026445307518436232780309466306576723277054727975951327091738096706892633483936760419352683719859812455960977800 : Int) * 1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 - (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * 52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309) * (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 : Int) = (-786586612051633208966865067918745345972630627025727725050461146498126538664658433460305096243968805211642902863255353161827300823159042830021502931317994975 : Int) * 52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 * 1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) = N3.frac (-786586612051633208966865067918745345972630627025727725050461146498126538664658433460305096243968805211642902863255353161827300823159042830021502931317994975) (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6046825060789044277333069197544731871456214180452111870330817484086065617460387269046497306534157065598971362588714950802408393546442281950053108547584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-786586612051633208966865067918745345972630627025727725050461146498126538664658433460305096243968805211642902863255353161827300823159042830021502931317994975 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768) * (6046825060789044277333069197544731871456214180452111870330817484086065617460387269046497306534157065598971362588714950802408393546442281950053108547584000000000000000000000 : Int) = (8007605759678967156569924083388698851262597191859090977800557076908415645225838570130802475814755176736323815839636398194305625046707945194437574020585115135697971916300181 : Int) * 12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogK : Rat) * L2.lo)) = N3.frac (8007605759678967156569924083388698851262597191859090977800557076908415645225838570130802475814755176736323815839636398194305625046707945194437574020585115135697971916300181) (6046825060789044277333069197544731871456214180452111870330817484086065617460387269046497306534157065598971362588714950802408393546442281950053108547584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3230666934585109337844026445307518436232780309466306576723277054727975951327091738096706892633483936760419352683719859812455960977800 : Int) * 1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 + (56451130649678845796485597147410406568141061914808349638042834447393395205929410873689398038767697885980297533524632795155048370361328125 : Int) * 52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309) * (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 : Int) = (-786586612051633207724940193625810738449947489782698780551357784372342846627716075617650401713521765990476146010365999670260755085617121336610438783368776225 : Int) * 52083834438208231737194760467594221718045014564695632943041738696172661938042517588335407734296554013311848676793734442983486812098309 * 1152828297262169616754327339433575412153467498269409755735274049853278243798935098368672719944792778039546726454149885136833851576609865861465252426980261888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) = N3.frac (-786586612051633207724940193625810738449947489782698780551357784372342846627716075617650401713521765990476146010365999670260755085617121336610438783368776225) (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1033383012326 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1811587324269123683471085819109904219098306068709072473298287792626580097398326583150771417056102936919287712999378390929310338191815503496588253813826125824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-786586612051633207724940193625810738449947489782698780551357784372342846627716075617650401713521765990476146010365999670260755085617121336610438783368776225 : Int) * 1033383012326 + (1 : Int) * 12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768) * (1811587324269123683471085819109904219098306068709072473298287792626580097398326583150771417056102936919287712999378390929310338191815503496588253813826125824 : Int) = (-112369516005623107789767884210844218697166082082634738284587740927501964877228682697562871039503687773286600525802774963772068971190119877271130822765120151 : Int) * 12681111269883865784297600733769329533688142480963507313088014548386060681788286082055399919392720558435013990995648736505172367342708524476117776696782880768 * 1033383012326 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogUp - q11EdgeS004G004082P01LogDown) / q11EdgeS004G004082P01LogDown)) = N3.frac (-112369516005623107789767884210844218697166082082634738284587740927501964877228682697562871039503687773286600525802774963772068971190119877271130822765120151) (1811587324269123683471085819109904219098306068709072473298287792626580097398326583150771417056102936919287712999378390929310338191815503496588253813826125824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1811587324269123683471085819109904219098306068709072473298287792626580097398326583150771417056102936919287712999378390929310338191815503496588253813826125824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (863832151541292039619009885363533124493744882921730267190116783440866516780055324149499615219165295085567337512673564400344056220920325992864729792512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-112369516005623107789767884210844218697166082082634738284587740927501964877228682697562871039503687773286600525802774963772068971190119877271130822765120151 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1811587324269123683471085819109904219098306068709072473298287792626580097398326583150771417056102936919287712999378390929310338191815503496588253813826125824) * (863832151541292039619009885363533124493744882921730267190116783440866516780055324149499615219165295085567337512673564400344056220920325992864729792512000000000000000000000 : Int) = (1143943679954974091720498053163077498843610046932799446814545026501258951348365476656034319338858809564160105981632404414468307235225484156100346642839274157388653670284157 : Int) * 1811587324269123683471085819109904219098306068709072473298287792626580097398326583150771417056102936919287712999378390929310338191815503496588253813826125824 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogUp - q11EdgeS004G004082P01LogDown) / q11EdgeS004G004082P01LogDown)) + ((q11EdgeS004G004082P01LogK : Rat) * L2.hi)) = N3.frac (1143943679954974091720498053163077498843610046932799446814545026501258951348365476656034319338858809564160105981632404414468307235225484156100346642839274157388653670284157) (863832151541292039619009885363533124493744882921730267190116783440866516780055324149499615219165295085567337512673564400344056220920325992864729792512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6046825060789044277333069197544731871456214180452111870330817484086065617460387269046497306534157065598971362588714950802408393546442281950053108547584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1456046033232 : Int) * 6046825060789044277333069197544731871456214180452111870330817484086065617460387269046497306534157065598971362588714950802408393546442281950053108547584000000000000000000000 ≤ (8007605759678967156569924083388698851262597191859090977800557076908415645225838570130802475814755176736323815839636398194305625046707945194437574020585115135697971916300181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3359061535413984550680800761535166422910371492878842643862378566587448389457021277180586732050505303209897554379908073780135651191311579749632757496164227593146038753427456 rfl
  have hInt115 : (8007605759678967156569924083388698851262597191859090977800557076908415645225838570130802475814755176736323815839636398194305625046707945194437574020585115135697971916300181 : Int) * 1099511627776 < ((1456046033232 : Int)+1) * 6046825060789044277333069197544731871456214180452111870330817484086065617460387269046497306534157065598971362588714950802408393546442281950053108547584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2687763525375059726652268436009565448545842687573269226468438917498617228003365991865910574483651762389073808208806877022272742355130702200420351051419772406853961246572543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogK : Rat) * L2.lo))) = N3.frac (1456046033232) 1099511627776 := root129_rdn_cert (1456046033232 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (863832151541292039619009885363533124493744882921730267190116783440866516780055324149499615219165295085567337512673564400344056220920325992864729792512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1456046033234 : Int)-1) * 863832151541292039619009885363533124493744882921730267190116783440866516780055324149499615219165295085567337512673564400344056220920325992864729792512000000000000000000000 < (1143943679954974091720498053163077498843610046932799446814545026501258951348365476656034319338858809564160105981632404414468307235225484156100346642839274157388653670284157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535144684652718656187854262260852259992713092649988490153295328482728616877519507463382007447044143507699025876849252885872840419677741324574476581433414487250263533944831 rfl
  have hInt119 : (1143943679954974091720498053163077498843610046932799446814545026501258951348365476656034319338858809564160105981632404414468307235225484156100346642839274157388653670284157 : Int) * 1099511627776 ≤ (1456046033234 : Int) * 863832151541292039619009885363533124493744882921730267190116783440866516780055324149499615219165295085567337512673564400344056220920325992864729792512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328687466888573383431155623102680864501031790271741777036821454958137899902535816686117607772121151577868311635824311514471215801242584668290253211078585512749736466055168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogUp - q11EdgeS004G004082P01LogDown) / q11EdgeS004G004082P01LogDown)) + ((q11EdgeS004G004082P01LogK : Rat) * L2.hi))) = N3.frac (1456046033234) 1099511627776 := root129_rup_cert (1456046033234 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082P01LogPositive.lo = N3.frac (91002877077) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G004082P01LogPositive.hi = N3.frac (728023016617) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1456046033232 : Int) * 68719476736 = (91002877077 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogK : Rat) * L2.lo))) = q11EdgeS004G004082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1456046033234 : Int) * 549755813888 = (728023016617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082P01LogY * q11EdgeS004G004082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P01LogY) * q11EdgeS004G004082P01LogP6) / ((1 : Rat) - (q11EdgeS004G004082P01LogY ^ 2))))) + ((q11EdgeS004G004082P01LogUp - q11EdgeS004G004082P01LogDown) / q11EdgeS004G004082P01LogDown)) + ((q11EdgeS004G004082P01LogK : Rat) * L2.hi))) = q11EdgeS004G004082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082P01LogValue : QI := ⟨((91002877077 : Rat) / 68719476736), ((728023016617 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082P01LogValue_exact : logI q11EdgeS004G004082P01LogArgument = q11EdgeS004G004082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P01LogArgument q11EdgeS004G004082P01LogK q11EdgeS004G004082P01LogPositive q11EdgeS004G004082P01LogValue q11EdgeS004G004082P01LogK_exact q11EdgeS004G004082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P01LogArgument = N3.frac (106743316281785574057956392309859051515969) (28393518191990735674788697294800006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28393518191990735674788697294800006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28393518191990735674788697294800006249999 rfl
  have hInt7 : (0 : Int) * 28393518191990735674788697294800006250000 < (106743316281785574057956392309859051515969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106743316281785574057956392309859051515968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P01LogPositive.lo = N3.frac (91002877077) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G004082P01LogPositive.hi = N3.frac (728023016617) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G004082P01LogValue.lo = N3.frac (91002877077) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G004082P01LogValue.hi = N3.frac (728023016617) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (91002877077 : Int) * 68719476736 = (91002877077 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G004082P01LogPositive.lo = q11EdgeS004G004082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (728023016617 : Int) * 549755813888 = (728023016617 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G004082P01LogPositive.hi = q11EdgeS004G004082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P01AtanMagnitude : Rat := ((310970573599418206687 : Rat) / 100202887368750000000)
def q11EdgeS004G004082P01AtanReduced : Rat := ((100202887368750000000 : Rat) / 310970573599418206687)
def q11EdgeS004G004082P01AtanRatio : Rat := ((89840975875581793313 : Rat) / 1344085181766422826748)
def q11EdgeS004G004082P01AtanDown : Rat := ((73493256949 : Rat) / 1099511627776)
def q11EdgeS004G004082P01AtanUp : Rat := ((36746628475 : Rat) / 549755813888)
def q11EdgeS004G004082P01AtanIndex : Nat := 1
theorem q11EdgeS004G004082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P01AtanArgument = q11EdgeS004G004082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P01AtanArgument = N3.frac (310970573599418206687) (100202887368750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt5 : (0 : Int) * 100202887368750000000 ≤ (310970573599418206687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310970573599418206687 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P01AtanMagnitude = N3.frac (310970573599418206687) (100202887368750000000) := rfl
  have hInt8 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (310970573599418206687 : Int) * 100202887368750000000 = (310970573599418206687 : Int) * 100202887368750000000 := rfl
  have hBridge11 : q11EdgeS004G004082P01AtanArgument = q11EdgeS004G004082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P01AtanMagnitude = q11EdgeS004G004082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P01AtanMagnitude = N3.frac (310970573599418206687) (100202887368750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt5 : (1 : Int) * 100202887368750000000 < (310970573599418206687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210767686230668206686 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 100202887368750000000 * (310970573599418206687 : Int) = (100202887368750000000 : Int) * 1 * (310970573599418206687 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P01AtanMagnitude) = N3.frac (100202887368750000000) (310970573599418206687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P01AtanReduced = N3.frac (100202887368750000000) (310970573599418206687) := rfl
  have hInt14 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (100202887368750000000 : Int) * 310970573599418206687 = (100202887368750000000 : Int) * 310970573599418206687 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P01AtanMagnitude) = q11EdgeS004G004082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P01AtanIndex_exact : atIdx q11EdgeS004G004082P01AtanReduced = q11EdgeS004G004082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P01AtanReduced = N3.frac (100202887368750000000) (310970573599418206687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (310970573599418206687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310970573599418206686 rfl
  have hInt12 : (1 : Int) * 310970573599418206687 ≤ (100202887368750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490652525350581793313 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (310970573599418206687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310970573599418206686 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (100202887368750000000 : Int) * 8 < (3 : Int) * 310970573599418206687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131288621848254620060 rfl
  have hBridge25 : q11EdgeS004G004082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082P01AtanIndex]
theorem q11EdgeS004G004082P01AtanRatio_exact : (q11EdgeS004G004082P01AtanReduced - (q11EdgeS004G004082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P01AtanReduced * ((q11EdgeS004G004082P01AtanIndex : Rat) / 4)) = q11EdgeS004G004082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P01AtanReduced = N3.frac (100202887368750000000) (310970573599418206687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1243882294397672826748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((100202887368750000000 : Int) * 4 - (1 : Int) * 310970573599418206687) * (1243882294397672826748 : Int) = (89840975875581793313 : Int) * 310970573599418206687 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082P01AtanReduced - ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (89840975875581793313) (1243882294397672826748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100202887368750000000 : Int) * (1 : Int) * (310970573599418206687 : Int) = (25050721842187500000 : Int) * 310970573599418206687 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082P01AtanReduced * ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (25050721842187500000) (310970573599418206687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 310970573599418206687 + (25050721842187500000 : Int) * 1) * (310970573599418206687 : Int) = (336021295441605706687 : Int) * 1 * 310970573599418206687 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P01AtanReduced * ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (336021295441605706687) (310970573599418206687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1243882294397672826748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (310970573599418206687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1344085181766422826748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336021295441605706687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (89840975875581793313 : Int) * 310970573599418206687 * (1344085181766422826748 : Int) = (89840975875581793313 : Int) * 1243882294397672826748 * (336021295441605706687 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P01AtanReduced - ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P01AtanReduced * ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (89840975875581793313) (1344085181766422826748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P01AtanRatio = N3.frac (89840975875581793313) (1344085181766422826748) := rfl
  have hInt35 : (1344085181766422826748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1344085181766422826748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (89840975875581793313 : Int) * 1344085181766422826748 = (89840975875581793313 : Int) * 1344085181766422826748 := rfl
  have hBridge38 : ((q11EdgeS004G004082P01AtanReduced - ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P01AtanReduced * ((q11EdgeS004G004082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P01AtanDown_exact : rdn q11EdgeS004G004082P01AtanRatio = q11EdgeS004G004082P01AtanDown := by
  have hBridge1 : q11EdgeS004G004082P01AtanRatio = N3.frac (89840975875581793313) (1344085181766422826748) := rfl
  have hInt2 : 0 < (1344085181766422826748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73493256949 : Int) * 1344085181766422826748 ≤ (89840975875581793313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1042201909836147790036 rfl
  have hInt4 : (89840975875581793313 : Int) * 1099511627776 < ((73493256949 : Int)+1) * 1344085181766422826748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301883271930275036711 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P01AtanRatio) = N3.frac (73493256949) 1099511627776 := root129_rdn_cert (73493256949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73493256949 : Int) * 1099511627776 = (73493256949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P01AtanRatio) = q11EdgeS004G004082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P01AtanUp_exact : rup q11EdgeS004G004082P01AtanRatio = q11EdgeS004G004082P01AtanUp := by
  have hBridge1 : q11EdgeS004G004082P01AtanRatio = N3.frac (89840975875581793313) (1344085181766422826748) := rfl
  have hInt2 : 0 < (1344085181766422826748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73493256950 : Int)-1) * 1344085181766422826748 < (89840975875581793313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042201909836147790035 rfl
  have hInt4 : (89840975875581793313 : Int) * 1099511627776 ≤ (73493256950 : Int) * 1344085181766422826748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301883271930275036712 rfl
  have hBridge5 : (rup q11EdgeS004G004082P01AtanRatio) = N3.frac (73493256950) 1099511627776 := root129_rup_cert (73493256950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P01AtanUp = N3.frac (36746628475) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73493256950 : Int) * 549755813888 = (36746628475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P01AtanRatio) = q11EdgeS004G004082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P01AtanH0 : Rat := ((1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G004082P01AtanH1 : Rat := ((351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G004082P01AtanH2 : Rat := ((174361577164473940277980365946083216646606474273460430066608829647333060299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G004082P01AtanH3 : Rat := ((144187711496704398500533964980452207518576739915535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G004082P01AtanH4 : Rat := ((13249572686408175290670527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P01AtanP1 : Rat := ((5401258816971736788601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082P01AtanP2 : Rat := ((29173596807914925649469631499152584563537201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082P01AtanP3 : Rat := ((157574146981529008016246007368500497834852224821874740940936245801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082P01AtanP4 : Rat := ((851098750710783939261856374438346355466739347947274028756756652944818436128944910914401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082P01AtanP5 : Rat := ((4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082P01AtanP6 : Rat := ((24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082P01AtanH6_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 6 0 = q11EdgeS004G004082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P01AtanH5_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 5 1 = q11EdgeS004G004082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5401258816971736788601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH6)) = q11EdgeS004G004082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P01AtanDown ^ 2) 5 0 q11EdgeS004G004082P01AtanH6 q11EdgeS004G004082P01AtanH5 q11EdgeS004G004082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97e8068936b01a94 : q11EdgeS004G004082P01AtanH4 = N3.frac (13249572686408175290670527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanH4_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 4 2 = q11EdgeS004G004082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH4 = N3.frac (13249572686408175290670527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97e8068936b01a94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5401258816971736788601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5401258816971736788601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH5) = N3.frac (-5401258816971736788601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5401258816971736788601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249572686408175290670527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH5)) = N3.frac (13249572686408175290670527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249572686408175290670527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249572686408175290670527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH5)) = q11EdgeS004G004082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P01AtanDown ^ 2) 4 1 q11EdgeS004G004082P01AtanH5 q11EdgeS004G004082P01AtanH4 q11EdgeS004G004082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cdec08c15547ca8e : q11EdgeS004G004082P01AtanH3 = N3.frac (144187711496704398500533964980452207518576739915535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanH3_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 3 3 = q11EdgeS004G004082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH3 = N3.frac (144187711496704398500533964980452207518576739915535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdec08c15547ca8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P01AtanH4 = N3.frac (13249572686408175290670527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97e8068936b01a94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5401258816971736788601 : Int) * (13249572686408175290670527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71564371293570057375833351208544489622940262727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH4) = N3.frac (-71564371293570057375833351208544489622940262727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71564371293570057375833351208544489622940262727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144187711496704398500533964980452207518576739915535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH4)) = N3.frac (144187711496704398500533964980452207518576739915535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144187711496704398500533964980452207518576739915535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144187711496704398500533964980452207518576739915535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH4)) = q11EdgeS004G004082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P01AtanDown ^ 2) 3 2 q11EdgeS004G004082P01AtanH4 q11EdgeS004G004082P01AtanH3 q11EdgeS004G004082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2a890f0854d5a5c : q11EdgeS004G004082P01AtanH2 = N3.frac (174361577164473940277980365946083216646606474273460430066608829647333060299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanH2_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 2 4 = q11EdgeS004G004082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH2 = N3.frac (174361577164473940277980365946083216646606474273460430066608829647333060299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2a890f0854d5a5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P01AtanH3 = N3.frac (144187711496704398500533964980452207518576739915535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdec08c15547ca8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5401258816971736788601 : Int) * (144187711496704398500533964980452207518576739915535 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-111256449717221670153217325493143284062886303445169357486036856127259505 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH3) = N3.frac (-111256449717221670153217325493143284062886303445169357486036856127259505) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-111256449717221670153217325493143284062886303445169357486036856127259505 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174361577164473940277980365946083216646606474273460430066608829647333060299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH3)) = N3.frac (174361577164473940277980365946083216646606474273460430066608829647333060299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174361577164473940277980365946083216646606474273460430066608829647333060299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174361577164473940277980365946083216646606474273460430066608829647333060299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH3)) = q11EdgeS004G004082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P01AtanDown ^ 2) 2 3 q11EdgeS004G004082P01AtanH3 q11EdgeS004G004082P01AtanH2 q11EdgeS004G004082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b91754bd34158f47 : q11EdgeS004G004082P01AtanH1 = N3.frac (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanH1_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 1 5 = q11EdgeS004G004082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH1 = N3.frac (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b91754bd34158f47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P01AtanH2 = N3.frac (174361577164473940277980365946083216646606474273460430066608829647333060299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2a890f0854d5a5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5401258816971736788601 : Int) * (174361577164473940277980365946083216646606474273460430066608829647333060299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-941772006000712710977910304552465460620698861710682862339529971352474671472203853383207748851699 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH2) = N3.frac (-941772006000712710977910304552465460620698861710682862339529971352474671472203853383207748851699) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-941772006000712710977910304552465460620698861710682862339529971352474671472203853383207748851699 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH2)) = N3.frac (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH2)) = q11EdgeS004G004082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P01AtanDown ^ 2) 1 4 q11EdgeS004G004082P01AtanH2 q11EdgeS004G004082P01AtanH1 q11EdgeS004G004082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_53e73f0967911abd : q11EdgeS004G004082P01AtanH0 = N3.frac (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanH0_exact : hsum (-q11EdgeS004G004082P01AtanDown ^ 2) 0 6 = q11EdgeS004G004082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge8 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (-5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P01AtanH0 = N3.frac (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53e73f0967911abd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P01AtanH1 = N3.frac (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b91754bd34158f47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5401258816971736788601 : Int) * (351496088920949450884200671213423633448825547327137024178922335319313780082333486900405536595683341 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1898521349415359829332502825258689357882002419796842791321167696077865408696170202521088618447567850776633767942454395941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH1) = N3.frac (-1898521349415359829332502825258689357882002419796842791321167696077865408696170202521088618447567850776633767942454395941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1898521349415359829332502825258689357882002419796842791321167696077865408696170202521088618447567850776633767942454395941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH1)) = N3.frac (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P01AtanDown ^ 2)) * q11EdgeS004G004082P01AtanH1)) = q11EdgeS004G004082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P01AtanDown ^ 2) 0 5 q11EdgeS004G004082P01AtanH1 q11EdgeS004G004082P01AtanH0 q11EdgeS004G004082P01AtanH1_exact hBridge33
theorem q11EdgeS004G004082P01AtanP0_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3410e2bb42a4bd9f : q11EdgeS004G004082P01AtanP1 = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanP1_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP1 = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3410e2bb42a4bd9f
  have hBridge2 : q11EdgeS004G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge10 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5401258816971736788601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01AtanP0 * (q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5401258816971736788601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5401258816971736788601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P01AtanP0 * (q11EdgeS004G004082P01AtanDown ^ 2)) = q11EdgeS004G004082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01AtanDown ^ 2) 0 q11EdgeS004G004082P01AtanP0 q11EdgeS004G004082P01AtanP1 q11EdgeS004G004082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c280d2d5c01f4e89 : q11EdgeS004G004082P01AtanP2 = N3.frac (29173596807914925649469631499152584563537201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanP2_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP2 = N3.frac (29173596807914925649469631499152584563537201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c280d2d5c01f4e89
  have hBridge2 : q11EdgeS004G004082P01AtanP1 = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3410e2bb42a4bd9f
  have hBridge3 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge10 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5401258816971736788601 : Int) * (5401258816971736788601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29173596807914925649469631499152584563537201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01AtanP1 * (q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (29173596807914925649469631499152584563537201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29173596807914925649469631499152584563537201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29173596807914925649469631499152584563537201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P01AtanP1 * (q11EdgeS004G004082P01AtanDown ^ 2)) = q11EdgeS004G004082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01AtanDown ^ 2) 1 q11EdgeS004G004082P01AtanP1 q11EdgeS004G004082P01AtanP2 q11EdgeS004G004082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_783ce0fca32c13a6 : q11EdgeS004G004082P01AtanP3 = N3.frac (157574146981529008016246007368500497834852224821874740940936245801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanP3_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP3 = N3.frac (157574146981529008016246007368500497834852224821874740940936245801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_783ce0fca32c13a6
  have hBridge2 : q11EdgeS004G004082P01AtanP2 = N3.frac (29173596807914925649469631499152584563537201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c280d2d5c01f4e89
  have hBridge3 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge10 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29173596807914925649469631499152584563537201 : Int) * (5401258816971736788601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (157574146981529008016246007368500497834852224821874740940936245801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01AtanP2 * (q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (157574146981529008016246007368500497834852224821874740940936245801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157574146981529008016246007368500497834852224821874740940936245801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (157574146981529008016246007368500497834852224821874740940936245801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P01AtanP2 * (q11EdgeS004G004082P01AtanDown ^ 2)) = q11EdgeS004G004082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01AtanDown ^ 2) 2 q11EdgeS004G004082P01AtanP2 q11EdgeS004G004082P01AtanP3 q11EdgeS004G004082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73cdafd95fafa097 : q11EdgeS004G004082P01AtanP4 = N3.frac (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanP4_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP4 = N3.frac (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73cdafd95fafa097
  have hBridge2 : q11EdgeS004G004082P01AtanP3 = N3.frac (157574146981529008016246007368500497834852224821874740940936245801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_783ce0fca32c13a6
  have hBridge3 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge10 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157574146981529008016246007368500497834852224821874740940936245801 : Int) * (5401258816971736788601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01AtanP3 * (q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P01AtanP3 * (q11EdgeS004G004082P01AtanDown ^ 2)) = q11EdgeS004G004082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01AtanDown ^ 2) 3 q11EdgeS004G004082P01AtanP3 q11EdgeS004G004082P01AtanP4 q11EdgeS004G004082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b0fd79bb44f1d6ec : q11EdgeS004G004082P01AtanP5 = N3.frac (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanP5_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP5 = N3.frac (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0fd79bb44f1d6ec
  have hBridge2 : q11EdgeS004G004082P01AtanP4 = N3.frac (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73cdafd95fafa097
  have hBridge3 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge10 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851098750710783939261856374438346355466739347947274028756756652944818436128944910914401 : Int) * (5401258816971736788601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01AtanP4 * (q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P01AtanP4 * (q11EdgeS004G004082P01AtanDown ^ 2)) = q11EdgeS004G004082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01AtanDown ^ 2) 4 q11EdgeS004G004082P01AtanP4 q11EdgeS004G004082P01AtanP5 q11EdgeS004G004082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fa2a2d907a7b8bf : q11EdgeS004G004082P01AtanP6 = N3.frac (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanP6_exact : (q11EdgeS004G004082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P01AtanP6 = N3.frac (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fa2a2d907a7b8bf
  have hBridge2 : q11EdgeS004G004082P01AtanP5 = N3.frac (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0fd79bb44f1d6ec
  have hBridge3 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73493256949 : Int) * (73493256949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5401258816971736788601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P01AtanDown ^ 2) = (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanDown) := pow_two q11EdgeS004G004082P01AtanDown
  have hBridge10 : (q11EdgeS004G004082P01AtanDown ^ 2) = N3.frac (5401258816971736788601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4597004631390251985007330526238399852636615370404507045433278197461074974173835969641702984283618062143543001 : Int) * (5401258816971736788601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P01AtanP5 * (q11EdgeS004G004082P01AtanDown ^ 2)) = N3.frac (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P01AtanP5 * (q11EdgeS004G004082P01AtanDown ^ 2)) = q11EdgeS004G004082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P01AtanDown ^ 2) 5 q11EdgeS004G004082P01AtanP5 q11EdgeS004G004082P01AtanP6 q11EdgeS004G004082P01AtanP5_exact hBridge19
def q11EdgeS004G004082P01AtanSeries : QI := ⟨((1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093 : Rat) / (6435 * 2 ^ 520)), ((1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G004082P01AtanShifted : QI := ⟨((656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557 : Rat) / (613689422607421875 * 2 ^ 520)), ((656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G004082P01AtanPositive : QI := ⟨((2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G004082P01AtanValue : QI := ⟨((1384367839555 : Rat) / 1099511627776), ((1384367839557 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dd30d3c1fc39235b : q11EdgeS004G004082P01AtanSeries.lo = N3.frac (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0884c3c794fb0851 : q11EdgeS004G004082P01AtanSeries.hi = N3.frac (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanSeries_exact : atser q11EdgeS004G004082P01AtanRatio = q11EdgeS004G004082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P01AtanRatio q11EdgeS004G004082P01AtanDown q11EdgeS004G004082P01AtanUp q11EdgeS004G004082P01AtanH0 q11EdgeS004G004082P01AtanP6 q11EdgeS004G004082P01AtanSeries
    q11EdgeS004G004082P01AtanDown_exact q11EdgeS004G004082P01AtanUp_exact q11EdgeS004G004082P01AtanH0_exact q11EdgeS004G004082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P01AtanDown = N3.frac (73493256949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P01AtanUp = N3.frac (36746628475) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G004082P01AtanH0 = N3.frac (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53e73f0967911abd
  have hBridge7 : q11EdgeS004G004082P01AtanP6 = N3.frac (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fa2a2d907a7b8bf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73493256949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73493256949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (73493256949 : Int) * (1276315168303604392050347487316232188435322365030668796059855213791542707489640221139153361255220658709995436358567554825179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (93800558612042978027801120830068370643221732840845314094143418010919176724643275527744979463046953038266729478917582204341525021918871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanH0) = N3.frac (93800558612042978027801120830068370643221732840845314094143418010919176724643275527744979463046953038266729478917582204341525021918871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73493256949 : Int) * (24829611796956507388173431051358265486797277655128505427943518178483032579310058794670128983372370889082088481906952142079890131601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) = N3.frac (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) / (13 : Rat)) = N3.frac (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((93800558612042978027801120830068370643221732840845314094143418010919176724643275527744979463046953038266729478917582204341525021918871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanH0) - ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) / (13 : Rat))) = N3.frac (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((93800558612042978027801120830068370643221732840845314094143418010919176724643275527744979463046953038266729478917582204341525021918871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1824809039737646213656646852032408220876150893782055457030194186150305956387972372136989021069957802298637507554340971287323320727441717745349 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1474172923604864468508512291236677484305927645392331460419309224070398047665847952022314218337515048132004866737389695444825413776463452698158605654725034362603 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanH0) + ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) / (13 : Rat))) = N3.frac (1474172923604864468508512291236677484305927645392331460419309224070398047665847952022314218337515048132004866737389695444825413776463452698158605654725034362603) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36746628475 : Int) * 1099511627776 - (73493256949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082P01AtanUp - q11EdgeS004G004082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1474172923604864468508512291236677484305927645392331460419309224070398047665847952022314218337515048132004866737389695444825413776463452698158605654725034362603 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanH0) + ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P01AtanUp - q11EdgeS004G004082P01AtanDown)) = N3.frac (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082P01AtanSeries.lo = N3.frac (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd30d3c1fc39235b
  have hBridge52 : q11EdgeS004G004082P01AtanSeries.hi = N3.frac (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0884c3c794fb0851
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanH0) - ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) / (13 : Rat))) = q11EdgeS004G004082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanH0) + ((q11EdgeS004G004082P01AtanDown * q11EdgeS004G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P01AtanUp - q11EdgeS004G004082P01AtanDown)) = q11EdgeS004G004082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d20685c7c9760cba : q11EdgeS004G004082P01AtanShifted.lo = N3.frac (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84c417259385e131 : q11EdgeS004G004082P01AtanShifted.hi = N3.frac (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanShifted_exact : atanS q11EdgeS004G004082P01AtanReduced = q11EdgeS004G004082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P01AtanReduced q11EdgeS004G004082P01AtanRatio q11EdgeS004G004082P01AtanIndex q11EdgeS004G004082P01AtanSeries q11EdgeS004G004082P01AtanShifted
    q11EdgeS004G004082P01AtanIndex_exact q11EdgeS004G004082P01AtanRatio_exact q11EdgeS004G004082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P01AtanSeries.lo = N3.frac (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd30d3c1fc39235b
  have hBridge9 : q11EdgeS004G004082P01AtanSeries.hi = N3.frac (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0884c3c794fb0851
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1474172923604862661947562950966925964225544133308192793029924379835495587773603663219417394244866632512874007479165419793692934978901878248071085487424466467093 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082P01AtanSeries.lo) = N3.frac (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1474172923624952920429795701245618062479646670569823689467358313426176722701037219161619410102989217905218437571803181746591665394795660421654825770671011645163 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082P01AtanSeries.hi) = N3.frac (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P01AtanShifted.lo = N3.frac (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d20685c7c9760cba
  have hBridge21 : q11EdgeS004G004082P01AtanShifted.hi = N3.frac (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84c417259385e131
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082P01AtanSeries.lo) = q11EdgeS004G004082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082P01AtanSeries.hi) = q11EdgeS004G004082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7569a616dcc59450 : q11EdgeS004G004082P01AtanPositive.lo = N3.frac (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e95baee64dfbd3a9 : q11EdgeS004G004082P01AtanPositive.hi = N3.frac (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P01AtanPositive_exact : atanP q11EdgeS004G004082P01AtanMagnitude = q11EdgeS004G004082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P01AtanMagnitude q11EdgeS004G004082P01AtanReduced q11EdgeS004G004082P01AtanShifted q11EdgeS004G004082P01AtanPositive
    q11EdgeS004G004082P01AtanReduced_exact q11EdgeS004G004082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P01AtanMagnitude = N3.frac (310970573599418206687) (100202887368750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt7 : (1 : Int) * 100202887368750000000 < (310970573599418206687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210767686230668206686 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P01AtanShifted.lo = N3.frac (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d20685c7c9760cba
  have hBridge24 : q11EdgeS004G004082P01AtanShifted.hi = N3.frac (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84c417259385e131
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (656617720722048707458460400175577172680541043523091946175257890833947029096675129606636459387329325538119151673786930487419637952433079726927583332601851125395068288646612219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P01AtanShifted.hi) = N3.frac (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (656617720720132751101800728084891082996053598750016874669657653011690625627886321899607022680472931524928586432898885938032885615959809168088489144290777652322643030767991557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P01AtanShifted.lo) = N3.frac (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P01AtanPositive.lo = N3.frac (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7569a616dcc59450
  have hBridge46 : q11EdgeS004G004082P01AtanPositive.hi = N3.frac (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e95baee64dfbd3a9
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P01AtanShifted.hi) = q11EdgeS004G004082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P01AtanShifted.lo) = q11EdgeS004G004082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P01AtanValue_exact : atanI q11EdgeS004G004082P01AtanArgument = q11EdgeS004G004082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P01AtanArgument q11EdgeS004G004082P01AtanMagnitude q11EdgeS004G004082P01AtanPositive q11EdgeS004G004082P01AtanValue
    q11EdgeS004G004082P01AtanMagnitude_exact q11EdgeS004G004082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P01AtanArgument = N3.frac (310970573599418206687) (100202887368750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt7 : (0 : Int) * 100202887368750000000 ≤ (310970573599418206687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310970573599418206687 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P01AtanPositive.lo = N3.frac (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7569a616dcc59450
  have hBridge10 : q11EdgeS004G004082P01AtanPositive.hi = N3.frac (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e95baee64dfbd3a9
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1384367839555 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 774619743629649664578110841742782252501279353106061778615987463186612816257551894351060968933151384814021423452566572711328789830168692923118744914666352010422456737842855936 rfl
  have hInt13 : (2652149847629450853966249403805194035452235072752897562094425298690712564358282249337450104569797438959977537754477797285470249970385791045515812664343140895102777387374246661 : Int) * 1099511627776 < ((1384367839555 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1331807112551517628775376728165777801950129803522650413416510532183249281728856181716323335478567940312574157783518332983102514757108557506698162589097103989577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P01AtanPositive.lo) = N3.frac (1384367839555) 1099511627776 := root129_rdn_cert (1384367839555 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1384367839557 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 774809191487336956863470318819660975512262309378062556974482420625490335300203822036125164039422389013180322794210575033477236553659155175434031434206813316188161206206332927 rfl
  have hInt17 : (2652149847631366810333441210176785961603489955375515433872282582296112528787233547021328851766585873353505024517424438460489980213039486132827063375590600620324287182771684603 : Int) * 1099511627776 ≤ (1384367839557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1331617664693830336490017251088899078939146847250649635058015574744371762686204254031259140372296936113415258441874330660954068033618095254382876069556642683811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G004082P01AtanPositive.hi) = N3.frac (1384367839557) 1099511627776 := root129_rup_cert (1384367839557 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P01AtanValue.lo = N3.frac (1384367839555) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G004082P01AtanValue.hi = N3.frac (1384367839557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1384367839555 : Int) * 1099511627776 = (1384367839555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P01AtanPositive.lo) = q11EdgeS004G004082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1384367839557 : Int) * 1099511627776 = (1384367839557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P01AtanPositive.hi) = q11EdgeS004G004082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P01 : EV := ⟨⟨((137656440269 : Rat) / 1099511627776), ((137656440273 : Rat) / 1099511627776)⟩, ⟨((91002877077 : Rat) / 137438953472), ((728023016617 : Rat) / 1099511627776)⟩, ⟨((1384367839555 : Rat) / 1099511627776), ((1384367839557 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G004082P01AtU_exact : edge q11EdgeS004G004082P01U q11EdgeS004G004082Y = q11EdgeS004G004082P01 := by
  refine q11Edge082_exact q11EdgeS004G004082P01U q11EdgeS004G004082Y q11EdgeS004G004082P01LogArgument q11EdgeS004G004082P01AtanArgument q11EdgeS004G004082P01LogValue q11EdgeS004G004082P01AtanValue q11EdgeS004G004082P01
    q11EdgeS004G004082P01LogArgument_exact q11EdgeS004G004082P01AtanArgument_exact q11EdgeS004G004082P01LogValue_exact q11EdgeS004G004082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P01U = N3.frac (310970573599418206687) (168503763138960002500) := rfl
  have hBridge5 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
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
  have hInt17 : 0 < (168503763138960002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168503763138960002499 rfl
  have hInt18 : (0 : Int) * 168503763138960002500 ≤ (310970573599418206687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310970573599418206687 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P01LogValue.lo = N3.frac (91002877077) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G004082P01LogValue.hi = N3.frac (728023016617) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (91002877077 : Int) * (137438953472 : Int) = (91002877077 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) = N3.frac (91002877077) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (728023016617 : Int) * (1099511627776 : Int) = (728023016617 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) = N3.frac (728023016617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P01AtanValue.lo = N3.frac (1384367839555) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G004082P01AtanValue.hi = N3.frac (1384367839557) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((91002877077 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-46436076395 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) - (1 : Rat)) = N3.frac (-46436076395) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4631796172382486490813300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (310970573599418206687 : Int) * (-46436076395 : Int) * (4631796172382486490813300736000 : Int) = (-2888050662451910794654286370673 : Int) * 168503763138960002500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2888050662451910794654286370673) (4631796172382486490813300736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (62591840167330898524504064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (1384367839555 : Int) * (62591840167330898524504064 : Int) = (46864072535084268959765625 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.lo) = N3.frac (46864072535084268959765625) (62591840167330898524504064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4631796172382486490813300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (62591840167330898524504064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4631796172382486490813300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2888050662451910794654286370673 : Int) * 62591840167330898524504064 + (46864072535084268959765625 : Int) * 4631796172382486490813300736000) * (4631796172382486490813300736000 : Int) = (579890705144325108368369879327 : Int) * 4631796172382486490813300736000 * 62591840167330898524504064 := rfl
  have hBridge57 : ((q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.lo)) = N3.frac (579890705144325108368369879327) (4631796172382486490813300736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((728023016617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-371488611159 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) - (1 : Rat)) = N3.frac (-371488611159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (310970573599418206687 : Int) * (-371488611159 : Int) * (185271846895299459632532029440000 : Int) = (-115522026497765461212572036620233 : Int) * 168503763138960002500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) - (1 : Rat))) = N3.frac (-115522026497765461212572036620233) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (1384367839557 : Int) * (2315898086191243245406650368 : Int) = (1733970683800623023695546875 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.hi) = N3.frac (1733970683800623023695546875) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5007347213386471881960325120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-115522026497765461212572036620233 : Int) * 2315898086191243245406650368 + (1733970683800623023695546875 : Int) * 185271846895299459632532029440000) * (5007347213386471881960325120000 : Int) = (626908870440118396839776037291 : Int) * 185271846895299459632532029440000 * 2315898086191243245406650368 := rfl
  have hBridge77 : ((q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.hi)) = N3.frac (626908870440118396839776037291) (5007347213386471881960325120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4631796172382486490813300736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (137656440269 : Int) * 4631796172382486490813300736000 ≤ (579890705144325108368369879327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3656777866713415454560723402752 rfl
  have hInt80 : (579890705144325108368369879327 : Int) * 1099511627776 < ((137656440269 : Int)+1) * 4631796172382486490813300736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975018305669071036252577333247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.lo))) = N3.frac (137656440269) 1099511627776 := root129_rdn_cert (137656440269 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5007347213386471881960325120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((137656440273 : Int)-1) * 5007347213386471881960325120000 < (626908870440118396839776037291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4127562571586755870125054754815 rfl
  have hInt84 : (626908870440118396839776037291 : Int) * 1099511627776 ≤ (137656440273 : Int) * 5007347213386471881960325120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 879784641799716011835270365184 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.hi))) = N3.frac (137656440273) 1099511627776 := root129_rup_cert (137656440273 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P01.g.lo = N3.frac (137656440269) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (137656440269 : Int) * 1099511627776 = (137656440269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.lo))) = q11EdgeS004G004082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P01.g.hi = N3.frac (137656440273) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (137656440273 : Int) * 1099511627776 = (137656440273 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P01AtanValue.hi))) = q11EdgeS004G004082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P01.l.lo = N3.frac (91002877077) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (91002877077 : Int) * 137438953472 = (91002877077 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.lo) = q11EdgeS004G004082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P01.l.hi = N3.frac (728023016617) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (728023016617 : Int) * 1099511627776 = (728023016617 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P01LogValue.hi) = q11EdgeS004G004082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P01.a.lo = N3.frac (1384367839555) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1384367839555 : Int) * 1099511627776 = (1384367839555 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G004082P01AtanValue.lo = q11EdgeS004G004082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P01.a.hi = N3.frac (1384367839557) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1384367839557 : Int) * 1099511627776 = (1384367839557 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G004082P01AtanValue.hi = q11EdgeS004G004082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P01_exact : edge (q11EdgeS004G004082X - pinnedEdge 1) q11EdgeS004G004082Y = q11EdgeS004G004082P01 := by
  rw [q11EdgeS004G004082P01U_exact]
  exact q11EdgeS004G004082P01AtU_exact

end Li2Lean.P0.Q11Data
end
