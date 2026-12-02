/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P07U : Rat := ((11237055308457168763 : Rat) / 10766735858330325625)
def q11EdgeS004G010082P07LogArgument : Rat := ((177540215249173684359192492848362950169 : Rat) / 115922601043056053667116637518531640625)
def q11EdgeS004G010082P07AtanArgument : Rat := ((11237055308457168763 : Rat) / 7160223686718750000)
theorem q11EdgeS004G010082P07U_exact : q11EdgeS004G010082X - pinnedEdge 7 = q11EdgeS004G010082P07U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (36 : Int) * 86133886866642605000) * (10766735858330325625 : Int) = (11237055308457168763 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 7) = N3.frac (11237055308457168763) (10766735858330325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P07U = N3.frac (11237055308457168763) (10766735858330325625) := rfl
  have hInt9 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11237055308457168763 : Int) * 10766735858330325625 = (11237055308457168763 : Int) * 10766735858330325625 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 7) = q11EdgeS004G010082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P07LogArgument_exact : q11EdgeS004G010082P07U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P07LogArgument := by
  have hBridge1 : q11EdgeS004G010082P07U = N3.frac (11237055308457168763) (10766735858330325625) := rfl
  have hInt2 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11237055308457168763 : Int) * (11237055308457168763 : Int) * (115922601043056053667116637518531640625 : Int) = (126271412005325436214050891285862950169 : Int) * 10766735858330325625 * 10766735858330325625 := rfl
  have hBridge6 : (q11EdgeS004G010082P07U * q11EdgeS004G010082P07U) = N3.frac (126271412005325436214050891285862950169) (115922601043056053667116637518531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07U ^ 2) = (q11EdgeS004G010082P07U * q11EdgeS004G010082P07U) := pow_two q11EdgeS004G010082P07U
  have hBridge8 : (q11EdgeS004G010082P07U ^ 2) = N3.frac (126271412005325436214050891285862950169) (115922601043056053667116637518531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((126271412005325436214050891285862950169 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 115922601043056053667116637518531640625) * (115922601043056053667116637518531640625 : Int) = (177540215249173684359192492848362950169 : Int) * 115922601043056053667116637518531640625 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P07U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (177540215249173684359192492848362950169) (115922601043056053667116637518531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P07LogArgument = N3.frac (177540215249173684359192492848362950169) (115922601043056053667116637518531640625) := rfl
  have hInt23 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177540215249173684359192492848362950169 : Int) * 115922601043056053667116637518531640625 = (177540215249173684359192492848362950169 : Int) * 115922601043056053667116637518531640625 := rfl
  have hBridge26 : ((q11EdgeS004G010082P07U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P07AtanArgument_exact : q11EdgeS004G010082P07U / q11EdgeS004G010082Y = q11EdgeS004G010082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P07U = N3.frac (11237055308457168763) (10766735858330325625) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7160223686718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11237055308457168763 : Int) * 17226777373328521 * (7160223686718750000 : Int) = (11237055308457168763 : Int) * 10766735858330325625 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P07U / q11EdgeS004G010082Y) = N3.frac (11237055308457168763) (7160223686718750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P07AtanArgument = N3.frac (11237055308457168763) (7160223686718750000) := rfl
  have hInt10 : (7160223686718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7160223686718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11237055308457168763 : Int) * 7160223686718750000 = (11237055308457168763 : Int) * 7160223686718750000 := rfl
  have hBridge13 : (q11EdgeS004G010082P07U / q11EdgeS004G010082Y) = q11EdgeS004G010082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P07LogK : Int := 1
def q11EdgeS004G010082P07LogDown : Rat := ((210493390965 : Rat) / 274877906944)
def q11EdgeS004G010082P07LogUp : Rat := ((841973563861 : Rat) / 1099511627776)
def q11EdgeS004G010082P07LogY : Rat := ((-64384515979 : Rat) / 485371297909)
theorem q11EdgeS004G010082P07LogK_exact : logRed q11EdgeS004G010082P07LogArgument = q11EdgeS004G010082P07LogK := by
  have hBridge1 : q11EdgeS004G010082P07LogArgument = N3.frac (177540215249173684359192492848362950169) (115922601043056053667116637518531640625) := rfl
  have hInt2 : (115922601043056053667116637518531640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10689465966915682316430437364668416679 : Int) * 177540215249173684359192492848362950169 + (-16371355297316360179449812647662198190 : Int) * 115922601043056053667116637518531640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P07LogArgument.num = (177540215249173684359192492848362950169 : Int) ∧ q11EdgeS004G010082P07LogArgument.den = (115922601043056053667116637518531640625 : Nat) := N3.canonical hInt2 (10689465966915682316430437364668416679) (-16371355297316360179449812647662198190) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 177540215249173684359192492848362950169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (177540215249173684359192492848362950169 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 177540215249173684359192492848362950169 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 115922601043056053667116637518531640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (115922601043056053667116637518531640625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 115922601043056053667116637518531640625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (231845202086112107334233275037063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177540215249173684359192492848362950169 : Int) * 1 * (231845202086112107334233275037063281250 : Int) = (177540215249173684359192492848362950169 : Int) * 115922601043056053667116637518531640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P07LogArgument / pow2z (1 : Int)) = N3.frac (177540215249173684359192492848362950169) (231845202086112107334233275037063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (231845202086112107334233275037063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231845202086112107334233275037063281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (177540215249173684359192492848362950169 : Int) * 3 ≤ (4 : Int) * 231845202086112107334233275037063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394760162596927376259355621603164274493 rfl
  have hBridge42 : (q11EdgeS004G010082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (231845202086112107334233275037063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231845202086112107334233275037063281249 rfl
  have hInt45 : (2 : Int) * 231845202086112107334233275037063281250 ≤ (177540215249173684359192492848362950169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68930241575296838409110928470962288007 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 177540215249173684359192492848362950169 : Int) - (Nat.log2 115922601043056053667116637518531640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G010082P07LogDown_exact : rdn (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK) = q11EdgeS004G010082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogArgument = N3.frac (177540215249173684359192492848362950169) (115922601043056053667116637518531640625) := rfl
  have hInt10 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231845202086112107334233275037063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177540215249173684359192492848362950169 : Int) * 1 * (231845202086112107334233275037063281250 : Int) = (177540215249173684359192492848362950169 : Int) * 115922601043056053667116637518531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK) = N3.frac (177540215249173684359192492848362950169) (231845202086112107334233275037063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231845202086112107334233275037063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (841973563860 : Int) * 231845202086112107334233275037063281250 ≤ (177540215249173684359192492848362950169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34657505019734517067041574758748669144 rfl
  have hInt18 : (177540215249173684359192492848362950169 : Int) * 1099511627776 < ((841973563860 : Int)+1) * 231845202086112107334233275037063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197187697066377590267191700278314612105 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK)) = N3.frac (841973563860) 1099511627776 := root129_rdn_cert (841973563860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P07LogDown = N3.frac (210493390965) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (841973563860 : Int) * 274877906944 = (210493390965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK)) = q11EdgeS004G010082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P07LogUp_exact : rup (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK) = q11EdgeS004G010082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogArgument = N3.frac (177540215249173684359192492848362950169) (115922601043056053667116637518531640625) := rfl
  have hInt10 : (115922601043056053667116637518531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231845202086112107334233275037063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177540215249173684359192492848362950169 : Int) * 1 * (231845202086112107334233275037063281250 : Int) = (177540215249173684359192492848362950169 : Int) * 115922601043056053667116637518531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK) = N3.frac (177540215249173684359192492848362950169) (231845202086112107334233275037063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231845202086112107334233275037063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((841973563861 : Int)-1) * 231845202086112107334233275037063281250 < (177540215249173684359192492848362950169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34657505019734517067041574758748669143 rfl
  have hInt18 : (177540215249173684359192492848362950169 : Int) * 1099511627776 ≤ (841973563861 : Int) * 231845202086112107334233275037063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197187697066377590267191700278314612106 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK)) = N3.frac (841973563861) 1099511627776 := root129_rup_cert (841973563861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P07LogUp = N3.frac (841973563861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (841973563861 : Int) * 1099511627776 = (841973563861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P07LogArgument / pow2z q11EdgeS004G010082P07LogK)) = q11EdgeS004G010082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P07LogY_exact : logCoordinate q11EdgeS004G010082P07LogDown = q11EdgeS004G010082P07LogY := by
  have hBridge1 : q11EdgeS004G010082P07LogDown = N3.frac (210493390965) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((210493390965 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64384515979 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P07LogDown - (1 : Rat)) = N3.frac (-64384515979) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((210493390965 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (485371297909 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P07LogDown + (1 : Rat)) = N3.frac (485371297909) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64384515979 : Int) * 274877906944 * (485371297909 : Int) = (-64384515979 : Int) * 274877906944 * (485371297909 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P07LogDown - (1 : Rat)) / (q11EdgeS004G010082P07LogDown + (1 : Rat))) = N3.frac (-64384515979) (485371297909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P07LogDown = ((q11EdgeS004G010082P07LogDown - (1 : Rat)) / (q11EdgeS004G010082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P07LogDown = N3.frac (-64384515979) (485371297909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt23 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64384515979 : Int) * 485371297909 = (-64384515979 : Int) * 485371297909 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P07LogDown = q11EdgeS004G010082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P07LogH0 : Rat := ((361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324 : Rat) / 359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495)
def q11EdgeS004G010082P07LogH1 : Rat := ((513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469 : Rat) / 1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895)
def q11EdgeS004G010082P07LogH2 : Rat := ((1310928560925007552930842787898370294634305573953837508308367457258858144 : Rat) / 6472167454659068765204024875323497456203589319546396737197736610187700295)
def q11EdgeS004G010082P07LogH3 : Rat := ((5570822590702547169402406045367200571564942535359 : Rat) / 38461799434420823113559930224495944895932416471973)
def q11EdgeS004G010082P07LogH4 : Rat := ((2628746558253190462451060 : Rat) / 23322944386552855549455819)
def q11EdgeS004G010082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P07LogP1 : Rat := ((4145365897850106328441 : Rat) / 235585296833867227772281)
def q11EdgeS004G010082P07LogP2 : Rat := ((17184058427058618175209085922809437365490481 : Rat) / 55500432084301332054199033512981161465991942961)
def q11EdgeS004G010082P07LogP3 : Rat := ((71234209790192534620598543132970923366004993750008525600045070121 : Rat) / 13075085766988017707482878536007065568088059231406862095348962848864041)
def q11EdgeS004G010082P07LogP4 : Rat := ((295291864024564310624357546968106010446641035138067567952569195252869134521685701611361 : Rat) / 3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521)
def q11EdgeS004G010082P07LogP5 : Rat := ((1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201 : Rat) / 725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401)
def q11EdgeS004G010082P07LogP6 : Rat := ((5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641 : Rat) / 170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681)
theorem q11EdgeS004G010082P07LogH6_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 6 0 = q11EdgeS004G010082P07LogH6 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P07LogH5_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 5 1 = q11EdgeS004G010082P07LogH5 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145365897850106328441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 235585296833867227772281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH6)) = q11EdgeS004G010082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 5 0 q11EdgeS004G010082P07LogH6 q11EdgeS004G010082P07LogH5 q11EdgeS004G010082P07LogH6_exact hBridge32
theorem q11EdgeS004G010082P07LogH4_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 4 2 = q11EdgeS004G010082P07LogH4 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH4 = N3.frac (2628746558253190462451060) (23322944386552855549455819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2591438265172539505495091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145365897850106328441 : Int) * (1 : Int) * (2591438265172539505495091 : Int) = (4145365897850106328441 : Int) * 235585296833867227772281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH5) = N3.frac (4145365897850106328441) (2591438265172539505495091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2591438265172539505495091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23322944386552855549455819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2591438265172539505495091 + (4145365897850106328441 : Int) * 9) * (23322944386552855549455819 : Int) = (2628746558253190462451060 : Int) * 9 * 2591438265172539505495091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH5)) = N3.frac (2628746558253190462451060) (23322944386552855549455819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23322944386552855549455819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23322944386552855549455819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2628746558253190462451060 : Int) * 23322944386552855549455819 = (2628746558253190462451060 : Int) * 23322944386552855549455819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH5)) = q11EdgeS004G010082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 4 1 q11EdgeS004G010082P07LogH5 q11EdgeS004G010082P07LogH4 q11EdgeS004G010082P07LogH5_exact hBridge32
theorem q11EdgeS004G010082P07LogH3_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 3 3 = q11EdgeS004G010082P07LogH3 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH3 = N3.frac (5570822590702547169402406045367200571564942535359) (38461799434420823113559930224495944895932416471973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P07LogH4 = N3.frac (2628746558253190462451060) (23322944386552855549455819) := rfl
  have hInt19 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23322944386552855549455819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5494542776345831873365704317785134985133202353139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145365897850106328441 : Int) * (2628746558253190462451060 : Int) * (5494542776345831873365704317785134985133202353139 : Int) = (10897116336673613719528818226009369490248597460 : Int) * 235585296833867227772281 * 23322944386552855549455819 := rfl
  have hBridge23 : ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH4) = N3.frac (10897116336673613719528818226009369490248597460) (5494542776345831873365704317785134985133202353139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5494542776345831873365704317785134985133202353139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38461799434420823113559930224495944895932416471973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5494542776345831873365704317785134985133202353139 + (10897116336673613719528818226009369490248597460 : Int) * 7) * (38461799434420823113559930224495944895932416471973 : Int) = (5570822590702547169402406045367200571564942535359 : Int) * 7 * 5494542776345831873365704317785134985133202353139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH4)) = N3.frac (5570822590702547169402406045367200571564942535359) (38461799434420823113559930224495944895932416471973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38461799434420823113559930224495944895932416471973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38461799434420823113559930224495944895932416471973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5570822590702547169402406045367200571564942535359 : Int) * 38461799434420823113559930224495944895932416471973 = (5570822590702547169402406045367200571564942535359 : Int) * 38461799434420823113559930224495944895932416471973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH4)) = q11EdgeS004G010082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 3 2 q11EdgeS004G010082P07LogH4 q11EdgeS004G010082P07LogH3 q11EdgeS004G010082P07LogH4_exact hBridge32
theorem q11EdgeS004G010082P07LogH2_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 2 4 = q11EdgeS004G010082P07LogH2 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH2 = N3.frac (1310928560925007552930842787898370294634305573953837508308367457258858144) (6472167454659068765204024875323497456203589319546396737197736610187700295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P07LogH3 = N3.frac (5570822590702547169402406045367200571564942535359) (38461799434420823113559930224495944895932416471973) := rfl
  have hInt19 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38461799434420823113559930224495944895932416471973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1294433490931813753040804975064699491240717863909279347439547322037540059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145365897850106328441 : Int) * (5570822590702547169402406045367200571564942535359 : Int) * (1294433490931813753040804975064699491240717863909279347439547322037540059 : Int) = (3299013998638759978007562566734160678717542008911632173764027044263617 : Int) * 235585296833867227772281 * 38461799434420823113559930224495944895932416471973 := rfl
  have hBridge23 : ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH3) = N3.frac (3299013998638759978007562566734160678717542008911632173764027044263617) (1294433490931813753040804975064699491240717863909279347439547322037540059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294433490931813753040804975064699491240717863909279347439547322037540059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6472167454659068765204024875323497456203589319546396737197736610187700295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1294433490931813753040804975064699491240717863909279347439547322037540059 + (3299013998638759978007562566734160678717542008911632173764027044263617 : Int) * 5) * (6472167454659068765204024875323497456203589319546396737197736610187700295 : Int) = (1310928560925007552930842787898370294634305573953837508308367457258858144 : Int) * 5 * 1294433490931813753040804975064699491240717863909279347439547322037540059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH3)) = N3.frac (1310928560925007552930842787898370294634305573953837508308367457258858144) (6472167454659068765204024875323497456203589319546396737197736610187700295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6472167454659068765204024875323497456203589319546396737197736610187700295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6472167454659068765204024875323497456203589319546396737197736610187700295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1310928560925007552930842787898370294634305573953837508308367457258858144 : Int) * 6472167454659068765204024875323497456203589319546396737197736610187700295 = (1310928560925007552930842787898370294634305573953837508308367457258858144 : Int) * 6472167454659068765204024875323497456203589319546396737197736610187700295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH3)) = q11EdgeS004G010082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 2 3 q11EdgeS004G010082P07LogH3 q11EdgeS004G010082P07LogH2 q11EdgeS004G010082P07LogH3_exact hBridge32
theorem q11EdgeS004G010082P07LogH1_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 1 5 = q11EdgeS004G010082P07LogH1 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH1 = N3.frac (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469) (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P07LogH2 = N3.frac (1310928560925007552930842787898370294634305573953837508308367457258858144) (6472167454659068765204024875323497456203589319546396737197736610187700295) := rfl
  have hInt19 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6472167454659068765204024875323497456203589319546396737197736610187700295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145365897850106328441 : Int) * (1310928560925007552930842787898370294634305573953837508308367457258858144 : Int) * (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) = (5434278550976241750163340041984541252462960490364278373458518620875813743227330058919891673504 : Int) * 235585296833867227772281 * 6472167454659068765204024875323497456203589319546396737197736610187700295 := rfl
  have hBridge23 : ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH2) = N3.frac (5434278550976241750163340041984541252462960490364278373458518620875813743227330058919891673504) (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 + (5434278550976241750163340041984541252462960490364278373458518620875813743227330058919891673504 : Int) * 3) * (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) = (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469 : Int) * 3 * 1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH2)) = N3.frac (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469) (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469 : Int) * 1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 = (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469 : Int) * 1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH2)) = q11EdgeS004G010082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 1 4 q11EdgeS004G010082P07LogH2 q11EdgeS004G010082P07LogH1 q11EdgeS004G010082P07LogH2_exact hBridge32
theorem q11EdgeS004G010082P07LogH0_exact : hsum (q11EdgeS004G010082P07LogY ^ 2) 0 6 = q11EdgeS004G010082P07LogH0 := by
  have hBridge1 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt2 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge6 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge8 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P07LogH0 = N3.frac (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324) (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P07LogH1 = N3.frac (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469) (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895) := rfl
  have hInt19 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145365897850106328441 : Int) * (513683442205760117493324192154985821605971198021538736165957818027089542399982377242619670514469 : Int) * (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) = (2129405823610013993054012583268191768724916148280584533718926529429330593165311173189340291272882639229313387156712829 : Int) * 235585296833867227772281 * 1524747490964351627229482556339003841060524712593523373377497898218641185970265141551099336522895 := rfl
  have hBridge23 : ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH1) = N3.frac (2129405823610013993054012583268191768724916148280584533718926529429330593165311173189340291272882639229313387156712829) (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 + (2129405823610013993054012583268191768724916148280584533718926529429330593165311173189340291272882639229313387156712829 : Int) * 1) * (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) = (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324 : Int) * 1 * 359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH1)) = N3.frac (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324) (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324 : Int) * 359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 = (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324 : Int) * 359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P07LogY ^ 2) * q11EdgeS004G010082P07LogH1)) = q11EdgeS004G010082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 0 5 q11EdgeS004G010082P07LogH1 q11EdgeS004G010082P07LogH0 q11EdgeS004G010082P07LogH1_exact hBridge32
theorem q11EdgeS004G010082P07LogP0_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P07LogP0 := by
  have hBridge1 : q11EdgeS004G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P07LogP1_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P07LogP1 := by
  have hBridge1 : q11EdgeS004G010082P07LogP1 = N3.frac (4145365897850106328441) (235585296833867227772281) := rfl
  have hBridge2 : q11EdgeS004G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt4 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge8 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge10 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4145365897850106328441 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 1 * 235585296833867227772281 := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogP0 * (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4145365897850106328441 : Int) * 235585296833867227772281 = (4145365897850106328441 : Int) * 235585296833867227772281 := rfl
  have hBridge19 : (q11EdgeS004G010082P07LogP0 * (q11EdgeS004G010082P07LogY ^ 2)) = q11EdgeS004G010082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 0 q11EdgeS004G010082P07LogP0 q11EdgeS004G010082P07LogP1 q11EdgeS004G010082P07LogP0_exact hBridge19
theorem q11EdgeS004G010082P07LogP2_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P07LogP2 := by
  have hBridge1 : q11EdgeS004G010082P07LogP2 = N3.frac (17184058427058618175209085922809437365490481) (55500432084301332054199033512981161465991942961) := rfl
  have hBridge2 : q11EdgeS004G010082P07LogP1 = N3.frac (4145365897850106328441) (235585296833867227772281) := rfl
  have hBridge3 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt4 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge8 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge10 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge9.trans hBridge8
  have hInt11 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55500432084301332054199033512981161465991942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4145365897850106328441 : Int) * (4145365897850106328441 : Int) * (55500432084301332054199033512981161465991942961 : Int) = (17184058427058618175209085922809437365490481 : Int) * 235585296833867227772281 * 235585296833867227772281 := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogP1 * (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (17184058427058618175209085922809437365490481) (55500432084301332054199033512981161465991942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55500432084301332054199033512981161465991942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55500432084301332054199033512981161465991942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17184058427058618175209085922809437365490481 : Int) * 55500432084301332054199033512981161465991942961 = (17184058427058618175209085922809437365490481 : Int) * 55500432084301332054199033512981161465991942961 := rfl
  have hBridge19 : (q11EdgeS004G010082P07LogP1 * (q11EdgeS004G010082P07LogY ^ 2)) = q11EdgeS004G010082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 1 q11EdgeS004G010082P07LogP1 q11EdgeS004G010082P07LogP2 q11EdgeS004G010082P07LogP1_exact hBridge19
theorem q11EdgeS004G010082P07LogP3_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P07LogP3 := by
  have hBridge1 : q11EdgeS004G010082P07LogP3 = N3.frac (71234209790192534620598543132970923366004993750008525600045070121) (13075085766988017707482878536007065568088059231406862095348962848864041) := rfl
  have hBridge2 : q11EdgeS004G010082P07LogP2 = N3.frac (17184058427058618175209085922809437365490481) (55500432084301332054199033512981161465991942961) := rfl
  have hBridge3 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt4 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge8 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge10 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge9.trans hBridge8
  have hInt11 : (55500432084301332054199033512981161465991942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13075085766988017707482878536007065568088059231406862095348962848864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17184058427058618175209085922809437365490481 : Int) * (4145365897850106328441 : Int) * (13075085766988017707482878536007065568088059231406862095348962848864041 : Int) = (71234209790192534620598543132970923366004993750008525600045070121 : Int) * 55500432084301332054199033512981161465991942961 * 235585296833867227772281 := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogP2 * (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (71234209790192534620598543132970923366004993750008525600045070121) (13075085766988017707482878536007065568088059231406862095348962848864041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13075085766988017707482878536007065568088059231406862095348962848864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13075085766988017707482878536007065568088059231406862095348962848864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71234209790192534620598543132970923366004993750008525600045070121 : Int) * 13075085766988017707482878536007065568088059231406862095348962848864041 = (71234209790192534620598543132970923366004993750008525600045070121 : Int) * 13075085766988017707482878536007065568088059231406862095348962848864041 := rfl
  have hBridge19 : (q11EdgeS004G010082P07LogP2 * (q11EdgeS004G010082P07LogY ^ 2)) = q11EdgeS004G010082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 2 q11EdgeS004G010082P07LogP2 q11EdgeS004G010082P07LogP3 q11EdgeS004G010082P07LogP2_exact hBridge19
theorem q11EdgeS004G010082P07LogP4_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P07LogP4 := by
  have hBridge1 : q11EdgeS004G010082P07LogP4 = N3.frac (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361) (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521) := rfl
  have hBridge2 : q11EdgeS004G010082P07LogP3 = N3.frac (71234209790192534620598543132970923366004993750008525600045070121) (13075085766988017707482878536007065568088059231406862095348962848864041) := rfl
  have hBridge3 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt4 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge8 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge10 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge9.trans hBridge8
  have hInt11 : (13075085766988017707482878536007065568088059231406862095348962848864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71234209790192534620598543132970923366004993750008525600045070121 : Int) * (4145365897850106328441 : Int) * (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 : Int) = (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361 : Int) * 13075085766988017707482878536007065568088059231406862095348962848864041 * 235585296833867227772281 := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogP3 * (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361) (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361 : Int) * 3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 = (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361 : Int) * 3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 := rfl
  have hBridge19 : (q11EdgeS004G010082P07LogP3 * (q11EdgeS004G010082P07LogY ^ 2)) = q11EdgeS004G010082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 3 q11EdgeS004G010082P07LogP3 q11EdgeS004G010082P07LogP4 q11EdgeS004G010082P07LogP3_exact hBridge19
theorem q11EdgeS004G010082P07LogP5_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P07LogP5 := by
  have hBridge1 : q11EdgeS004G010082P07LogP5 = N3.frac (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201) (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401) := rfl
  have hBridge2 : q11EdgeS004G010082P07LogP4 = N3.frac (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361) (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521) := rfl
  have hBridge3 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt4 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge8 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge10 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge9.trans hBridge8
  have hInt11 : (3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (295291864024564310624357546968106010446641035138067567952569195252869134521685701611361 : Int) * (4145365897850106328441 : Int) * (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 : Int) = (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201 : Int) * 3080297961544144701473702134018189577900049924431360350257571511552810476707606346567877447521 * 235585296833867227772281 := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogP4 * (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201) (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201 : Int) * 725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 = (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201 : Int) * 725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 := rfl
  have hBridge19 : (q11EdgeS004G010082P07LogP4 * (q11EdgeS004G010082P07LogY ^ 2)) = q11EdgeS004G010082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 4 q11EdgeS004G010082P07LogP4 q11EdgeS004G010082P07LogP5 q11EdgeS004G010082P07LogP4_exact hBridge19
theorem q11EdgeS004G010082P07LogP6_exact : (q11EdgeS004G010082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P07LogP6 := by
  have hBridge1 : q11EdgeS004G010082P07LogP6 = N3.frac (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641) (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681) := rfl
  have hBridge2 : q11EdgeS004G010082P07LogP5 = N3.frac (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201) (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401) := rfl
  have hBridge3 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hInt4 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge8 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge10 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge9.trans hBridge8
  have hInt11 : (725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224092823040019545889947932675719244983717297130582383594620745237914875859515940931537393646818177203018201 : Int) * (4145365897850106328441 : Int) * (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 : Int) = (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641 : Int) * 725672909607133468468937923802399287210240588507456238855460123587141570537070667389907814348343122589961257315965401 * 235585296833867227772281 := rfl
  have hBridge15 : (q11EdgeS004G010082P07LogP5 * (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641) (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641 : Int) * 170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 = (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641 : Int) * 170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 := rfl
  have hBridge19 : (q11EdgeS004G010082P07LogP5 * (q11EdgeS004G010082P07LogY ^ 2)) = q11EdgeS004G010082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07LogY ^ 2) 5 q11EdgeS004G010082P07LogP5 q11EdgeS004G010082P07LogP6 q11EdgeS004G010082P07LogP5_exact hBridge19
def q11EdgeS004G010082P07LogPositive : QI := ⟨((117173418157 : Rat) / 274877906944), ((58586709081 : Rat) / 137438953472)⟩
theorem q11EdgeS004G010082P07LogPositive_exact : logPos q11EdgeS004G010082P07LogArgument q11EdgeS004G010082P07LogK = q11EdgeS004G010082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P07LogArgument q11EdgeS004G010082P07LogK q11EdgeS004G010082P07LogDown q11EdgeS004G010082P07LogUp q11EdgeS004G010082P07LogY q11EdgeS004G010082P07LogH0 q11EdgeS004G010082P07LogP6 q11EdgeS004G010082P07LogPositive
    q11EdgeS004G010082P07LogDown_exact q11EdgeS004G010082P07LogUp_exact q11EdgeS004G010082P07LogY_exact q11EdgeS004G010082P07LogH0_exact q11EdgeS004G010082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P07LogDown = N3.frac (210493390965) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G010082P07LogUp = N3.frac (841973563861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P07LogY = N3.frac (-64384515979) (485371297909) := rfl
  have hBridge7 : q11EdgeS004G010082P07LogH0 = N3.frac (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324) (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495) := rfl
  have hBridge8 : q11EdgeS004G010082P07LogP6 = N3.frac (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641) (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (210493390965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210493390964 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (485371297909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485371297908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64384515979 : Int) * 1 < (0 : Int) * 485371297909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64384515978 rfl
  have hBridge16 : q11EdgeS004G010082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082P07LogY) = N3.frac (64384515979) (485371297909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64384515979) (485371297909))
  have hInt18 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64384515979 : Int) * (361337496079141080885178284865455838937794007459471422767171687705064408009015291531193708393702728321260135758559586324 : Int) * (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) = (-23264539790119308770847092746183755327209248660284783014046829923683117216680620613645484695018619734576069056162688971701207871196 : Int) * 485371297909 * 359208090255531066892124272282187647169069091311190838233452761175635077415849980358004368102429845682030822371402873495 := rfl
  have hBridge22 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0) = N3.frac (-23264539790119308770847092746183755327209248660284783014046829923683117216680620613645484695018619734576069056162688971701207871196) (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23264539790119308770847092746183755327209248660284783014046829923683117216680620613645484695018619734576069056162688971701207871196 : Int) * (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) = (-46529079580238617541694185492367510654418497320569566028093659847366234433361241227290969390037239469152138112325377943402415742392 : Int) * 1 * 174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) = N3.frac (-46529079580238617541694185492367510654418497320569566028093659847366234433361241227290969390037239469152138112325377943402415742392) (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82978042188681401050587377931009711204358465299341131755004927787684638963156123494691780348550894517789975947603760332490440005138500640980152496617029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64384515979 : Int) * (5074312644433161947211146423384958266997703944236164686993696764611674791229080994608890924060605217395689615999649226515806954641 : Int) * (82978042188681401050587377931009711204358465299341131755004927787684638963156123494691780348550894517789975947603760332490440005138500640980152496617029 : Int) = (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * 485371297909 * 170957867814092639284306852660005525906517381579563885705382689082852327353101306134142277211368690663749397884678701252739097521044102849681 := rfl
  have hBridge32 : ((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) = N3.frac (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539) (82978042188681401050587377931009711204358465299341131755004927787684638963156123494691780348550894517789975947603760332490440005138500640980152496617029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (485371297909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64384515979 : Int) * (-64384515979 : Int) * (235585296833867227772281 : Int) = (4145365897850106328441 : Int) * 485371297909 * 485371297909 := rfl
  have hBridge37 : (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) = N3.frac (4145365897850106328441) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082P07LogY ^ 2) = (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogY) := pow_two q11EdgeS004G010082P07LogY
  have hBridge39 : (q11EdgeS004G010082P07LogY ^ 2) = N3.frac (4145365897850106328441) (235585296833867227772281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 235585296833867227772281 - (4145365897850106328441 : Int) * 1) * (235585296833867227772281 : Int) = (231439930936017121443840 : Int) * 1 * 235585296833867227772281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2)) = N3.frac (231439930936017121443840) (235585296833867227772281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (82978042188681401050587377931009711204358465299341131755004927787684638963156123494691780348550894517789975947603760332490440005138500640980152496617029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (235585296833867227772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (81517958087584484558806589494294057096747913223512821935408163245920329570794316324137802632813040472250461520003493956999797096292950589771562415554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (231439930936017121443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * 235585296833867227772281 * (81517958087584484558806589494294057096747913223512821935408163245920329570794316324137802632813040472250461520003493956999797096292950589771562415554560 : Int) = (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * 82978042188681401050587377931009711204358465299341131755004927787684638963156123494691780348550894517789975947603760332490440005138500640980152496617029 * (231439930936017121443840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))) = N3.frac (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539) (81517958087584484558806589494294057096747913223512821935408163245920329570794316324137802632813040472250461520003493956999797096292950589771562415554560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (81517958087584484558806589494294057096747913223512821935408163245920329570794316324137802632813040472250461520003493956999797096292950589771562415554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * (40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 : Int) = (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * 1 * 81517958087584484558806589494294057096747913223512821935408163245920329570794316324137802632813040472250461520003493956999797096292950589771562415554560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2)))) = N3.frac (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539) (40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G010082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G010082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((841973563861 : Int) * 274877906944 - (210493390965 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G010082P07LogUp - q11EdgeS004G010082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (841973563860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (210493390965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (841973563860 : Int) = (1 : Int) * 1099511627776 * (210493390965 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082P07LogUp - q11EdgeS004G010082P07LogDown) / q11EdgeS004G010082P07LogDown) = N3.frac (1) (841973563860) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-46529079580238617541694185492367510654418497320569566028093659847366234433361241227290969390037239469152138112325377943402415742392 : Int) * 40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 - (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * 174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955) * (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 : Int) = (-32632384742091849245985907609788432970041598380477260125605044292886387172727679622699402286437051640201534726989042159711642941306667667672899579747633 : Int) * 174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 * 40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) = N3.frac (-32632384742091849245985907609788432970041598380477260125605044292886387172727679622699402286437051640201534726989042159711642941306667667672899579747633) (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32632384742091849245985907609788432970041598380477260125605044292886387172727679622699402286437051640201534726989042159711642941306667667672899579747633 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840) * (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 : Int) = (4970887134363900745023859747782422677133044003267367903092751588714696920648490473187473377603132630072912362476787919727291662550431698058252807765398915138152985503 : Int) * 122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogK : Rat) * L2.lo)) = N3.frac (4970887134363900745023859747782422677133044003267367903092751588714696920648490473187473377603132630072912362476787919727291662550431698058252807765398915138152985503) (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-46529079580238617541694185492367510654418497320569566028093659847366234433361241227290969390037239469152138112325377943402415742392 : Int) * 40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 + (326707163537948660787710811383337544809761817953984670239421202813420977325840254346881350555648112183823546847053789683001963367162792708539 : Int) * 174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955) * (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 : Int) = (-32632384740131606264758215645062168101741573111618689217881136271449859955847153758744360760355763536867646053886100878629320203208655887469922823496399 : Int) * 174349296986740329403501856927727531808338014409007931769760627434257802232678798694796736622967773655305879573350445953400285021955 * 40758979043792242279403294747147028548373956611756410967704081622960164785397158162068901316406520236125230760001746978499898548146475294885781207777280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) = N3.frac (-32632384740131606264758215645062168101741573111618689217881136271449859955847153758744360760355763536867646053886100878629320203208655887469922823496399) (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (841973563860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24455387426275345367641976848288217129024373967053846580622448973776098871238294897241340789843912141675138456001048187099939128887885176931468724666368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32632384740131606264758215645062168101741573111618689217881136271449859955847153758744360760355763536867646053886100878629320203208655887469922823496399 : Int) * 841973563860 + (1 : Int) * 122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840) * (24455387426275345367641976848288217129024373967053846580622448973776098871238294897241340789843912141675138456001048187099939128887885176931468724666368 : Int) = (-6526476947997275937901417051516877444314186688855980790989550276457022801483958648936859886456928437054472839565138948879064347123501077550561520161731 : Int) * 122276937131376726838209884241441085645121869835269232903112244868880494356191474486206703949219560708375692280005240935499695644439425884657343623331840 * 841973563860 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogUp - q11EdgeS004G010082P07LogDown) / q11EdgeS004G010082P07LogDown)) = N3.frac (-6526476947997275937901417051516877444314186688855980790989550276457022801483958648936859886456928437054472839565138948879064347123501077550561520161731) (24455387426275345367641976848288217129024373967053846580622448973776098871238294897241340789843912141675138456001048187099939128887885176931468724666368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24455387426275345367641976848288217129024373967053846580622448973776098871238294897241340789843912141675138456001048187099939128887885176931468724666368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6526476947997275937901417051516877444314186688855980790989550276457022801483958648936859886456928437054472839565138948879064347123501077550561520161731 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 24455387426275345367641976848288217129024373967053846580622448973776098871238294897241340789843912141675138456001048187099939128887885176931468724666368) * (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 : Int) = (4970887134564693969034432113479846848133417349637950221999765937740093496405612381650377673382227414753791691501347606008943817279241771992387450803520846775407447137 : Int) * 24455387426275345367641976848288217129024373967053846580622448973776098871238294897241340789843912141675138456001048187099939128887885176931468724666368 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogUp - q11EdgeS004G010082P07LogDown) / q11EdgeS004G010082P07LogDown)) + ((q11EdgeS004G010082P07LogK : Rat) * L2.hi)) = N3.frac (4970887134564693969034432113479846848133417349637950221999765937740093496405612381650377673382227414753791691501347606008943817279241771992387450803520846775407447137) (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (468693672628 : Int) * 11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 ≤ (4970887134363900745023859747782422677133044003267367903092751588714696920648490473187473377603132630072912362476787919727291662550431698058252807765398915138152985503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805141659789320334502528041320250838962751922187891711531094670653331715339606145237097720684114248123826664294349019326117369986343562414845161535077012517660131328 rfl
  have hInt115 : (4970887134363900745023859747782422677133044003267367903092751588714696920648490473187473377603132630072912362476787919727291662550431698058252807765398915138152985503 : Int) * 1099511627776 < ((468693672628 : Int)+1) * 11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10856095783312250447034516888321576329036693977324326086998744355691014746546940417549643912656679429051284370099461342106882779210226441538835222464922987482339868671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogK : Rat) * L2.lo))) = N3.frac (468693672628) 1099511627776 := root129_rdn_cert (468693672628 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((468693672648 : Int)-1) * 11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 < (4970887134564693969034432113479846848133417349637950221999765937740093496405612381650377673382227414753791691501347606008943817279241771992387450803520846775407447137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16114819114904326716670125073407018616507013911841620566941344760358138414793816864479503474894140621019956019209600590894770118803064093068941978122887235540877311 rfl
  have hInt119 : (4970887134564693969034432113479846848133417349637950221999765937740093496405612381650377673382227414753791691501347606008943817279241771992387450803520846775407447137 : Int) * 1099511627776 ≤ (468693672648 : Int) * 11661237443101570781537044929641827167999445899512217798529839026344346461886546562786741633340793677175111034393810361433000149196570003953680384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11645122623986666454820374804568420149382938885600376177962897681583988323471752745922262129865899536554091078374600760842105379077766939860611442021877112764459122688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogUp - q11EdgeS004G010082P07LogDown) / q11EdgeS004G010082P07LogDown)) + ((q11EdgeS004G010082P07LogK : Rat) * L2.hi))) = N3.frac (468693672648) 1099511627776 := root129_rup_cert (468693672648 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082P07LogPositive.lo = N3.frac (117173418157) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G010082P07LogPositive.hi = N3.frac (58586709081) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (468693672628 : Int) * 274877906944 = (117173418157 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogK : Rat) * L2.lo))) = q11EdgeS004G010082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (468693672648 : Int) * 137438953472 = (58586709081 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082P07LogY * q11EdgeS004G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P07LogY) * q11EdgeS004G010082P07LogP6) / ((1 : Rat) - (q11EdgeS004G010082P07LogY ^ 2))))) + ((q11EdgeS004G010082P07LogUp - q11EdgeS004G010082P07LogDown) / q11EdgeS004G010082P07LogDown)) + ((q11EdgeS004G010082P07LogK : Rat) * L2.hi))) = q11EdgeS004G010082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082P07LogValue : QI := ⟨((117173418157 : Rat) / 274877906944), ((58586709081 : Rat) / 137438953472)⟩
theorem q11EdgeS004G010082P07LogValue_exact : logI q11EdgeS004G010082P07LogArgument = q11EdgeS004G010082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P07LogArgument q11EdgeS004G010082P07LogK q11EdgeS004G010082P07LogPositive q11EdgeS004G010082P07LogValue q11EdgeS004G010082P07LogK_exact q11EdgeS004G010082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P07LogArgument = N3.frac (177540215249173684359192492848362950169) (115922601043056053667116637518531640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (115922601043056053667116637518531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115922601043056053667116637518531640624 rfl
  have hInt7 : (0 : Int) * 115922601043056053667116637518531640625 < (177540215249173684359192492848362950169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177540215249173684359192492848362950168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P07LogPositive.lo = N3.frac (117173418157) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G010082P07LogPositive.hi = N3.frac (58586709081) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G010082P07LogValue.lo = N3.frac (117173418157) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G010082P07LogValue.hi = N3.frac (58586709081) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (117173418157 : Int) * 274877906944 = (117173418157 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G010082P07LogPositive.lo = q11EdgeS004G010082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58586709081 : Int) * 137438953472 = (58586709081 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G010082P07LogPositive.hi = q11EdgeS004G010082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P07AtanMagnitude : Rat := ((11237055308457168763 : Rat) / 7160223686718750000)
def q11EdgeS004G010082P07AtanReduced : Rat := ((7160223686718750000 : Rat) / 11237055308457168763)
def q11EdgeS004G010082P07AtanRatio : Rat := ((-5070271178496506289 : Rat) / 66428892293984925052)
def q11EdgeS004G010082P07AtanDown : Rat := ((-41960824005 : Rat) / 549755813888)
def q11EdgeS004G010082P07AtanUp : Rat := ((-83921648009 : Rat) / 1099511627776)
def q11EdgeS004G010082P07AtanIndex : Nat := 3
theorem q11EdgeS004G010082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P07AtanArgument = q11EdgeS004G010082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P07AtanArgument = N3.frac (11237055308457168763) (7160223686718750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7160223686718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7160223686718749999 rfl
  have hInt5 : (0 : Int) * 7160223686718750000 ≤ (11237055308457168763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11237055308457168763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P07AtanMagnitude = N3.frac (11237055308457168763) (7160223686718750000) := rfl
  have hInt8 : (7160223686718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7160223686718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11237055308457168763 : Int) * 7160223686718750000 = (11237055308457168763 : Int) * 7160223686718750000 := rfl
  have hBridge11 : q11EdgeS004G010082P07AtanArgument = q11EdgeS004G010082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P07AtanMagnitude = q11EdgeS004G010082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P07AtanMagnitude = N3.frac (11237055308457168763) (7160223686718750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7160223686718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7160223686718749999 rfl
  have hInt5 : (1 : Int) * 7160223686718750000 < (11237055308457168763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076831621738418762 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7160223686718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7160223686718750000 * (11237055308457168763 : Int) = (7160223686718750000 : Int) * 1 * (11237055308457168763 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P07AtanMagnitude) = N3.frac (7160223686718750000) (11237055308457168763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P07AtanReduced = N3.frac (7160223686718750000) (11237055308457168763) := rfl
  have hInt14 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7160223686718750000 : Int) * 11237055308457168763 = (7160223686718750000 : Int) * 11237055308457168763 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P07AtanMagnitude) = q11EdgeS004G010082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P07AtanIndex_exact : atIdx q11EdgeS004G010082P07AtanReduced = q11EdgeS004G010082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P07AtanReduced = N3.frac (7160223686718750000) (11237055308457168763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11237055308457168763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11237055308457168762 rfl
  have hInt12 : (1 : Int) * 11237055308457168763 ≤ (7160223686718750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46044734185292831237 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11237055308457168763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11237055308457168762 rfl
  have hInt24 : (3 : Int) * 11237055308457168763 ≤ (7160223686718750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23570623568378493711 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (11237055308457168763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11237055308457168762 rfl
  have hInt36 : (5 : Int) * 11237055308457168763 ≤ (7160223686718750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096512951464156185 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G010082P07AtanIndex]
theorem q11EdgeS004G010082P07AtanRatio_exact : (q11EdgeS004G010082P07AtanReduced - (q11EdgeS004G010082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P07AtanReduced * ((q11EdgeS004G010082P07AtanIndex : Rat) / 4)) = q11EdgeS004G010082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P07AtanReduced = N3.frac (7160223686718750000) (11237055308457168763) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G010082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G010082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44948221233828675052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7160223686718750000 : Int) * 4 - (3 : Int) * 11237055308457168763) * (44948221233828675052 : Int) = (-5070271178496506289 : Int) * 11237055308457168763 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082P07AtanReduced - ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5070271178496506289) (44948221233828675052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7160223686718750000 : Int) * (3 : Int) * (11237055308457168763 : Int) = (5370167765039062500 : Int) * 11237055308457168763 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082P07AtanReduced * ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (5370167765039062500) (11237055308457168763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11237055308457168763 + (5370167765039062500 : Int) * 1) * (11237055308457168763 : Int) = (16607223073496231263 : Int) * 1 * 11237055308457168763 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P07AtanReduced * ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16607223073496231263) (11237055308457168763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (44948221233828675052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11237055308457168763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66428892293984925052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16607223073496231263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5070271178496506289 : Int) * 11237055308457168763 * (66428892293984925052 : Int) = (-5070271178496506289 : Int) * 44948221233828675052 * (16607223073496231263 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P07AtanReduced - ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P07AtanReduced * ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5070271178496506289) (66428892293984925052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P07AtanRatio = N3.frac (-5070271178496506289) (66428892293984925052) := rfl
  have hInt35 : (66428892293984925052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (66428892293984925052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5070271178496506289 : Int) * 66428892293984925052 = (-5070271178496506289 : Int) * 66428892293984925052 := rfl
  have hBridge38 : ((q11EdgeS004G010082P07AtanReduced - ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P07AtanReduced * ((q11EdgeS004G010082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P07AtanDown_exact : rdn q11EdgeS004G010082P07AtanRatio = q11EdgeS004G010082P07AtanDown := by
  have hBridge1 : q11EdgeS004G010082P07AtanRatio = N3.frac (-5070271178496506289) (66428892293984925052) := rfl
  have hInt2 : 0 < (66428892293984925052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-83921648010 : Int) * 66428892293984925052 ≤ (-5070271178496506289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55572842312763863256 rfl
  have hInt4 : (-5070271178496506289 : Int) * 1099511627776 < ((-83921648010 : Int)+1) * 66428892293984925052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10856049981221061795 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P07AtanRatio) = N3.frac (-83921648010) 1099511627776 := root129_rdn_cert (-83921648010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-83921648010 : Int) * 549755813888 = (-41960824005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P07AtanRatio) = q11EdgeS004G010082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P07AtanUp_exact : rup q11EdgeS004G010082P07AtanRatio = q11EdgeS004G010082P07AtanUp := by
  have hBridge1 : q11EdgeS004G010082P07AtanRatio = N3.frac (-5070271178496506289) (66428892293984925052) := rfl
  have hInt2 : 0 < (66428892293984925052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-83921648009 : Int)-1) * 66428892293984925052 < (-5070271178496506289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55572842312763863255 rfl
  have hInt4 : (-5070271178496506289 : Int) * 1099511627776 ≤ (-83921648009 : Int) * 66428892293984925052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10856049981221061796 rfl
  have hBridge5 : (rup q11EdgeS004G010082P07AtanRatio) = N3.frac (-83921648009) 1099511627776 := root129_rup_cert (-83921648009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P07AtanUp = N3.frac (-83921648009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-83921648009 : Int) * 1099511627776 = (-83921648009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P07AtanRatio) = q11EdgeS004G010082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P07AtanH0 : Rat := ((193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G010082P07AtanH1 : Rat := ((640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G010082P07AtanH2 : Rat := ((2116932108683229608786378677987468144916475596738892366617052855779124293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G010082P07AtanH3 : Rat := ((1000251304465499018051511566989929703791420686871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G010082P07AtanH4 : Rat := ((3308699607179622972281759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G010082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P07AtanP1 : Rat := ((1760710751178584240025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G010082P07AtanP2 : Rat := ((3100102349315854383774256348335306812000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G010082P07AtanP3 : Rat := ((5458383536194411730314102043353865917900028697115712165450015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G010082P07AtanP4 : Rat := ((9610634576233679635260803174154308987011713617314082769529433630609022477515000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G010082P07AtanP5 : Rat := ((16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G010082P07AtanP6 : Rat := ((29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G010082P07AtanH6_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 6 0 = q11EdgeS004G010082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P07AtanH5_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 5 1 = q11EdgeS004G010082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1760710751178584240025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH6)) = q11EdgeS004G010082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P07AtanDown ^ 2) 5 0 q11EdgeS004G010082P07AtanH6 q11EdgeS004G010082P07AtanH5 q11EdgeS004G010082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_717ab1cbf85ef663 : q11EdgeS004G010082P07AtanH4 = N3.frac (3308699607179622972281759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanH4_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 4 2 = q11EdgeS004G010082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH4 = N3.frac (3308699607179622972281759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_717ab1cbf85ef663
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1760710751178584240025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1760710751178584240025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH5) = N3.frac (-1760710751178584240025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1760710751178584240025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308699607179622972281759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH5)) = N3.frac (3308699607179622972281759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308699607179622972281759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308699607179622972281759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH5)) = q11EdgeS004G010082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P07AtanDown ^ 2) 4 1 q11EdgeS004G010082P07AtanH5 q11EdgeS004G010082P07AtanH4 q11EdgeS004G010082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e1c6be70c7d5846c : q11EdgeS004G010082P07AtanH3 = N3.frac (1000251304465499018051511566989929703791420686871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanH3_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 3 3 = q11EdgeS004G010082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH3 = N3.frac (1000251304465499018051511566989929703791420686871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e1c6be70c7d5846c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P07AtanH4 = N3.frac (3308699607179622972281759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_717ab1cbf85ef663
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1760710751178584240025 : Int) * (3308699607179622972281759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-647295885642391173360250786073553174576133775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH4) = N3.frac (-647295885642391173360250786073553174576133775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-647295885642391173360250786073553174576133775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000251304465499018051511566989929703791420686871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH4)) = N3.frac (1000251304465499018051511566989929703791420686871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000251304465499018051511566989929703791420686871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000251304465499018051511566989929703791420686871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH4)) = q11EdgeS004G010082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P07AtanDown ^ 2) 3 2 q11EdgeS004G010082P07AtanH4 q11EdgeS004G010082P07AtanH3 q11EdgeS004G010082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21f48ae414d11c82 : q11EdgeS004G010082P07AtanH2 = N3.frac (2116932108683229608786378677987468144916475596738892366617052855779124293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanH2_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 2 4 = q11EdgeS004G010082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH2 = N3.frac (2116932108683229608786378677987468144916475596738892366617052855779124293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21f48ae414d11c82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P07AtanH3 = N3.frac (1000251304465499018051511566989929703791420686871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e1c6be70c7d5846c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1760710751178584240025 : Int) * (1000251304465499018051511566989929703791420686871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1761153225652807548705225518771138887693193337917338474600921030211775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH3) = N3.frac (-1761153225652807548705225518771138887693193337917338474600921030211775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1761153225652807548705225518771138887693193337917338474600921030211775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2116932108683229608786378677987468144916475596738892366617052855779124293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH3)) = N3.frac (2116932108683229608786378677987468144916475596738892366617052855779124293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2116932108683229608786378677987468144916475596738892366617052855779124293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2116932108683229608786378677987468144916475596738892366617052855779124293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH3)) = q11EdgeS004G010082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P07AtanDown ^ 2) 2 3 q11EdgeS004G010082P07AtanH3 q11EdgeS004G010082P07AtanH2 q11EdgeS004G010082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb98fd7cd8289127 : q11EdgeS004G010082P07AtanH1 = N3.frac (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanH1_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 1 5 = q11EdgeS004G010082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH1 = N3.frac (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb98fd7cd8289127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P07AtanH2 = N3.frac (2116932108683229608786378677987468144916475596738892366617052855779124293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21f48ae414d11c82
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1760710751178584240025 : Int) * (2116932108683229608786378677987468144916475596738892366617052855779124293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-745461024654742707481083252767479140960944155068222738255910384951627337700988976825084085465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH2) = N3.frac (-745461024654742707481083252767479140960944155068222738255910384951627337700988976825084085465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-745461024654742707481083252767479140960944155068222738255910384951627337700988976825084085465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH2)) = N3.frac (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH2)) = q11EdgeS004G010082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P07AtanDown ^ 2) 1 4 q11EdgeS004G010082P07AtanH2 q11EdgeS004G010082P07AtanH1 q11EdgeS004G010082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9aad80845698babe : q11EdgeS004G010082P07AtanH0 = N3.frac (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanH0_exact : hsum (-q11EdgeS004G010082P07AtanDown ^ 2) 0 6 = q11EdgeS004G010082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge8 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (-1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P07AtanH0 = N3.frac (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9aad80845698babe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P07AtanH1 = N3.frac (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb98fd7cd8289127
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1760710751178584240025 : Int) * (640228467574122007597934372800508159547461887149882297745865877447922144881855323506118812954997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-375752382022782074162493889888600360168281073358047146353347719879250397138026418560966828204520681240556754590384975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH1) = N3.frac (-375752382022782074162493889888600360168281073358047146353347719879250397138026418560966828204520681240556754590384975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-375752382022782074162493889888600360168281073358047146353347719879250397138026418560966828204520681240556754590384975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH1)) = N3.frac (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P07AtanDown ^ 2)) * q11EdgeS004G010082P07AtanH1)) = q11EdgeS004G010082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P07AtanDown ^ 2) 0 5 q11EdgeS004G010082P07AtanH1 q11EdgeS004G010082P07AtanH0 q11EdgeS004G010082P07AtanH1_exact hBridge33
theorem q11EdgeS004G010082P07AtanP0_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3fd4ae2590a9202 : q11EdgeS004G010082P07AtanP1 = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanP1_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP1 = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3fd4ae2590a9202
  have hBridge2 : q11EdgeS004G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge10 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1760710751178584240025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07AtanP0 * (q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760710751178584240025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1760710751178584240025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P07AtanP0 * (q11EdgeS004G010082P07AtanDown ^ 2)) = q11EdgeS004G010082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07AtanDown ^ 2) 0 q11EdgeS004G010082P07AtanP0 q11EdgeS004G010082P07AtanP1 q11EdgeS004G010082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a80913362d53aa4 : q11EdgeS004G010082P07AtanP2 = N3.frac (3100102349315854383774256348335306812000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanP2_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP2 = N3.frac (3100102349315854383774256348335306812000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a80913362d53aa4
  have hBridge2 : q11EdgeS004G010082P07AtanP1 = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3fd4ae2590a9202
  have hBridge3 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge10 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760710751178584240025 : Int) * (1760710751178584240025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3100102349315854383774256348335306812000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07AtanP1 * (q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (3100102349315854383774256348335306812000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3100102349315854383774256348335306812000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3100102349315854383774256348335306812000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P07AtanP1 * (q11EdgeS004G010082P07AtanDown ^ 2)) = q11EdgeS004G010082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07AtanDown ^ 2) 1 q11EdgeS004G010082P07AtanP1 q11EdgeS004G010082P07AtanP2 q11EdgeS004G010082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f3a1ff80dc38781 : q11EdgeS004G010082P07AtanP3 = N3.frac (5458383536194411730314102043353865917900028697115712165450015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanP3_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP3 = N3.frac (5458383536194411730314102043353865917900028697115712165450015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f3a1ff80dc38781
  have hBridge2 : q11EdgeS004G010082P07AtanP2 = N3.frac (3100102349315854383774256348335306812000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a80913362d53aa4
  have hBridge3 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge10 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3100102349315854383774256348335306812000625 : Int) * (1760710751178584240025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5458383536194411730314102043353865917900028697115712165450015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07AtanP2 * (q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (5458383536194411730314102043353865917900028697115712165450015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5458383536194411730314102043353865917900028697115712165450015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5458383536194411730314102043353865917900028697115712165450015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P07AtanP2 * (q11EdgeS004G010082P07AtanDown ^ 2)) = q11EdgeS004G010082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07AtanDown ^ 2) 2 q11EdgeS004G010082P07AtanP2 q11EdgeS004G010082P07AtanP3 q11EdgeS004G010082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edec2c7d21f89307 : q11EdgeS004G010082P07AtanP4 = N3.frac (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanP4_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP4 = N3.frac (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edec2c7d21f89307
  have hBridge2 : q11EdgeS004G010082P07AtanP3 = N3.frac (5458383536194411730314102043353865917900028697115712165450015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f3a1ff80dc38781
  have hBridge3 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge10 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5458383536194411730314102043353865917900028697115712165450015625 : Int) * (1760710751178584240025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07AtanP3 * (q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P07AtanP3 * (q11EdgeS004G010082P07AtanDown ^ 2)) = q11EdgeS004G010082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07AtanDown ^ 2) 3 q11EdgeS004G010082P07AtanP3 q11EdgeS004G010082P07AtanP4 q11EdgeS004G010082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3bcb9fdd1efd8cfe : q11EdgeS004G010082P07AtanP5 = N3.frac (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanP5_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP5 = N3.frac (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3bcb9fdd1efd8cfe
  have hBridge2 : q11EdgeS004G010082P07AtanP4 = N3.frac (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edec2c7d21f89307
  have hBridge3 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge10 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9610634576233679635260803174154308987011713617314082769529433630609022477515000390625 : Int) * (1760710751178584240025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07AtanP4 * (q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P07AtanP4 * (q11EdgeS004G010082P07AtanDown ^ 2)) = q11EdgeS004G010082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07AtanDown ^ 2) 4 q11EdgeS004G010082P07AtanP4 q11EdgeS004G010082P07AtanP5 q11EdgeS004G010082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_17615a4e011766c0 : q11EdgeS004G010082P07AtanP6 = N3.frac (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanP6_exact : (q11EdgeS004G010082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P07AtanP6 = N3.frac (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17615a4e011766c0
  have hBridge2 : q11EdgeS004G010082P07AtanP5 = N3.frac (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3bcb9fdd1efd8cfe
  have hBridge3 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41960824005 : Int) * (-41960824005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1760710751178584240025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P07AtanDown ^ 2) = (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanDown) := pow_two q11EdgeS004G010082P07AtanDown
  have hBridge10 : (q11EdgeS004G010082P07AtanDown ^ 2) = N3.frac (1760710751178584240025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16921547624023276694048134442100786893934898521462519748135308157480629685552305808597796104672343759765625 : Int) * (1760710751178584240025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P07AtanP5 * (q11EdgeS004G010082P07AtanDown ^ 2)) = N3.frac (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P07AtanP5 * (q11EdgeS004G010082P07AtanDown ^ 2)) = q11EdgeS004G010082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P07AtanDown ^ 2) 5 q11EdgeS004G010082P07AtanP5 q11EdgeS004G010082P07AtanP6 q11EdgeS004G010082P07AtanP5_exact hBridge19
def q11EdgeS004G010082P07AtanSeries : QI := ⟨((-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905 : Rat) / (1001 * 2 ^ 507)), ((-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G010082P07AtanShifted : QI := ⟨((113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603 : Rat) / (477313995361328125 * 2 ^ 507)), ((113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G010082P07AtanPositive : QI := ⟨((200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603 : Rat) / (477313995361328125 * 2 ^ 507)), ((200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G010082P07AtanValue : QI := ⟨((1103331122325 : Rat) / 1099511627776), ((1103331122327 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6df0f2b5d00e024f : q11EdgeS004G010082P07AtanSeries.lo = N3.frac (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcdfdf086a1bb019 : q11EdgeS004G010082P07AtanSeries.hi = N3.frac (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanSeries_exact : atser q11EdgeS004G010082P07AtanRatio = q11EdgeS004G010082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P07AtanRatio q11EdgeS004G010082P07AtanDown q11EdgeS004G010082P07AtanUp q11EdgeS004G010082P07AtanH0 q11EdgeS004G010082P07AtanP6 q11EdgeS004G010082P07AtanSeries
    q11EdgeS004G010082P07AtanDown_exact q11EdgeS004G010082P07AtanUp_exact q11EdgeS004G010082P07AtanH0_exact q11EdgeS004G010082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P07AtanDown = N3.frac (-41960824005) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G010082P07AtanUp = N3.frac (-83921648009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P07AtanH0 = N3.frac (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9aad80845698babe
  have hBridge7 : q11EdgeS004G010082P07AtanP6 = N3.frac (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17615a4e011766c0
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-41960824005 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41960824004 rfl
  have hBridge11 : q11EdgeS004G010082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-41960824005 : Int) * (193797334153809211483948615723619128471264674051495674033295842176243666492800227474488537275868343596654505981641604273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-8131895831066163923425792746842157971434221687648500285129975343655616681700305944680979140022593699210088432285883117885208973365 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanH0) = N3.frac (-8131895831066163923425792746842157971434221687648500285129975343655616681700305944680979140022593699210088432285883117885208973365) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082P07AtanDown) = N3.frac (41960824005) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-41960824005) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (41960824005 : Int) * (29793950828198210871941329325017123039822668912740906898372529516316444179774555481090701091617347518429913039707670312744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) = N3.frac (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) / (13 : Rat)) = N3.frac (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-8131895831066163923425792746842157971434221687648500285129975343655616681700305944680979140022593699210088432285883117885208973365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanH0) - (((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) / (13 : Rat))) = N3.frac (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-8131895831066163923425792746842157971434221687648500285129975343655616681700305944680979140022593699210088432285883117885208973365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1250178727115649117653407712492788943485429616656905896526700131960822090114926703119155013947416900025761074986628130641620193360595703125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-31950291205925360671459862398678305296469234658698385954973010718553127047188234907952274055973085813296407188425531969929772613929894828794236902207116655 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanH0) + (((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) / (13 : Rat))) = N3.frac (-31950291205925360671459862398678305296469234658698385954973010718553127047188234907952274055973085813296407188425531969929772613929894828794236902207116655) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-83921648009 : Int) * 549755813888 - (-41960824005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G010082P07AtanUp - q11EdgeS004G010082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-31950291205925360671459862398678305296469234658698385954973010718553127047188234907952274055973085813296407188425531969929772613929894828794236902207116655 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanH0) + (((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P07AtanUp - q11EdgeS004G010082P07AtanDown)) = N3.frac (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082P07AtanSeries.lo = N3.frac (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6df0f2b5d00e024f
  have hBridge53 : q11EdgeS004G010082P07AtanSeries.hi = N3.frac (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcdfdf086a1bb019
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanH0) - (((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) / (13 : Rat))) = q11EdgeS004G010082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082P07AtanDown * q11EdgeS004G010082P07AtanH0) + (((-q11EdgeS004G010082P07AtanDown) * q11EdgeS004G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P07AtanUp - q11EdgeS004G010082P07AtanDown)) = q11EdgeS004G010082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_74b7ae34d7c208ba : q11EdgeS004G010082P07AtanShifted.lo = N3.frac (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c394c9fc6ac314ee : q11EdgeS004G010082P07AtanShifted.hi = N3.frac (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanShifted_exact : atanS q11EdgeS004G010082P07AtanReduced = q11EdgeS004G010082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P07AtanReduced q11EdgeS004G010082P07AtanRatio q11EdgeS004G010082P07AtanIndex q11EdgeS004G010082P07AtanSeries q11EdgeS004G010082P07AtanShifted
    q11EdgeS004G010082P07AtanIndex_exact q11EdgeS004G010082P07AtanRatio_exact q11EdgeS004G010082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P07AtanSeries.lo = N3.frac (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6df0f2b5d00e024f
  have hBridge9 : q11EdgeS004G010082P07AtanSeries.hi = N3.frac (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcdfdf086a1bb019
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-31950291205925553198983838208642423921256958548195682711133975882061192159008556874554151754685366163168555090628135937135320554662013638304014433945397905 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G010082P07AtanSeries.lo) = N3.frac (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-31950291205543906777555283758100549091998658551269876831339266074753076251706667877854790488377818917646192898492550187940938625951581422586355118321423727 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G010082P07AtanSeries.hi) = N3.frac (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P07AtanShifted.lo = N3.frac (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74b7ae34d7c208ba
  have hBridge21 : q11EdgeS004G010082P07AtanShifted.hi = N3.frac (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c394c9fc6ac314ee
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G010082P07AtanSeries.lo) = q11EdgeS004G010082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G010082P07AtanSeries.hi) = q11EdgeS004G010082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d3d25424ef7e389c : q11EdgeS004G010082P07AtanPositive.lo = N3.frac (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eba252a26179bac : q11EdgeS004G010082P07AtanPositive.hi = N3.frac (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P07AtanPositive_exact : atanP q11EdgeS004G010082P07AtanMagnitude = q11EdgeS004G010082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P07AtanMagnitude q11EdgeS004G010082P07AtanReduced q11EdgeS004G010082P07AtanShifted q11EdgeS004G010082P07AtanPositive
    q11EdgeS004G010082P07AtanReduced_exact q11EdgeS004G010082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P07AtanMagnitude = N3.frac (11237055308457168763) (7160223686718750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7160223686718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7160223686718749999 rfl
  have hInt7 : (1 : Int) * 7160223686718750000 < (11237055308457168763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076831621738418762 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P07AtanShifted.lo = N3.frac (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74b7ae34d7c208ba
  have hBridge24 : q11EdgeS004G010082P07AtanShifted.hi = N3.frac (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c394c9fc6ac314ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (113459794075749110243777433672074961723732362664166613736689573693277305143138280324442137604569710075386809296679936649375470164465815043876708015952334926158505917074117 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P07AtanShifted.hi) = N3.frac (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (113459794075567127048545057839350203721079550676098542131021542134580786382147754052092406780398030870975090059101964620146396288192503318023775894546406609259617864332603 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P07AtanShifted.lo) = N3.frac (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P07AtanPositive.lo = N3.frac (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3d25424ef7e389c
  have hBridge46 : q11EdgeS004G010082P07AtanPositive.hi = N3.frac (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eba252a26179bac
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P07AtanShifted.hi) = q11EdgeS004G010082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P07AtanShifted.lo) = q11EdgeS004G010082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P07AtanValue_exact : atanI q11EdgeS004G010082P07AtanArgument = q11EdgeS004G010082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P07AtanArgument q11EdgeS004G010082P07AtanMagnitude q11EdgeS004G010082P07AtanPositive q11EdgeS004G010082P07AtanValue
    q11EdgeS004G010082P07AtanMagnitude_exact q11EdgeS004G010082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P07AtanArgument = N3.frac (11237055308457168763) (7160223686718750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7160223686718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7160223686718749999 rfl
  have hInt7 : (0 : Int) * 7160223686718750000 ≤ (11237055308457168763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11237055308457168763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P07AtanPositive.lo = N3.frac (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3d25424ef7e389c
  have hBridge10 : q11EdgeS004G010082P07AtanPositive.hi = N3.frac (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eba252a26179bac
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1103331122325 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183884111357796967014965495781723513275441454154839860006966417997410756136964790527671030708421813537575532498127189187442740002456691446320111152219055275377314578300928 rfl
  have hInt13 : (200686432303109626328121554878616749117866932229658345002022751701045301657326965614802192198217390503588299562882957968818828005289665850859400002420806134815410637452603 : Int) * 1099511627776 < ((1103331122325 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16107587769646759296265149147745892936036737256848851801674613464029058938784674159716259478237736102807620017234604701731239111461233263542062683044944724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P07AtanPositive.lo) = N3.frac (1103331122325) 1099511627776 := root129_rdn_cert (1103331122325 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1103331122327 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183985052547646388365255463676231174229251301062407272857425012585804440510517960933697382751729475345580635086586040616955335470589483123961652359845282920703299642458111 rfl
  have hInt17 : (200686432303291609524353889206978725752075897442373763638748174216800263977360697044459122097767817031436955251394227746249817644139786546158202019396324075263609559370437 : Int) * 1099511627776 ≤ (1103331122327 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16006646579797337945975181253238231982226890349281438951216018875635374565231503753689907434930074294802517428775753272218643643328441585900521475418717079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G010082P07AtanPositive.hi) = N3.frac (1103331122327) 1099511627776 := root129_rup_cert (1103331122327 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P07AtanValue.lo = N3.frac (1103331122325) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G010082P07AtanValue.hi = N3.frac (1103331122327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1103331122325 : Int) * 1099511627776 = (1103331122325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P07AtanPositive.lo) = q11EdgeS004G010082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1103331122327 : Int) * 1099511627776 = (1103331122327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P07AtanPositive.hi) = q11EdgeS004G010082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P07 : EV := ⟨⟨((-42301747721 : Rat) / 274877906944), ((-169206990871 : Rat) / 1099511627776)⟩, ⟨((117173418157 : Rat) / 549755813888), ((58586709081 : Rat) / 274877906944)⟩, ⟨((1103331122325 : Rat) / 1099511627776), ((1103331122327 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G010082P07AtU_exact : edge q11EdgeS004G010082P07U q11EdgeS004G010082Y = q11EdgeS004G010082P07 := by
  refine q11Edge082_exact q11EdgeS004G010082P07U q11EdgeS004G010082Y q11EdgeS004G010082P07LogArgument q11EdgeS004G010082P07AtanArgument q11EdgeS004G010082P07LogValue q11EdgeS004G010082P07AtanValue q11EdgeS004G010082P07
    q11EdgeS004G010082P07LogArgument_exact q11EdgeS004G010082P07AtanArgument_exact q11EdgeS004G010082P07LogValue_exact q11EdgeS004G010082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P07U = N3.frac (11237055308457168763) (10766735858330325625) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (10766735858330325625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10766735858330325624 rfl
  have hInt18 : (0 : Int) * 10766735858330325625 ≤ (11237055308457168763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11237055308457168763 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P07LogValue.lo = N3.frac (117173418157) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G010082P07LogValue.hi = N3.frac (58586709081) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (117173418157 : Int) * (549755813888 : Int) = (117173418157 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) = N3.frac (117173418157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (58586709081 : Int) * (274877906944 : Int) = (58586709081 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) = N3.frac (58586709081) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P07AtanValue.lo = N3.frac (1103331122325) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G010082P07AtanValue.hi = N3.frac (1103331122327) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((117173418157 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-432582395731 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) - (1 : Rat)) = N3.frac (-432582395731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5919075634713502428723937280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11237055308457168763 : Int) * (-432582395731 : Int) * (5919075634713502428723937280000 : Int) = (-4860952306294153248899917750753 : Int) * 10766735858330325625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4860952306294153248899917750753) (5919075634713502428723937280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69636183937805910926163968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1103331122325 : Int) * (69636183937805910926163968 : Int) = (46471162566855574318359375 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.lo) = N3.frac (46471162566855574318359375) (69636183937805910926163968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5919075634713502428723937280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69636183937805910926163968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5919075634713502428723937280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4860952306294153248899917750753 : Int) * 69636183937805910926163968 + (46471162566855574318359375 : Int) * 5919075634713502428723937280000) * (5919075634713502428723937280000 : Int) = (-910903488111429431839370875753 : Int) * 5919075634713502428723937280000 * 69636183937805910926163968 := rfl
  have hBridge57 : ((q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.lo)) = N3.frac (-910903488111429431839370875753) (5919075634713502428723937280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((58586709081 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-216291197863 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) - (1 : Rat)) = N3.frac (-216291197863) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10766735858330325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (174090459844514777315409920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11237055308457168763 : Int) * (-216291197863 : Int) * (174090459844514777315409920000 : Int) = (-142969185477587293304636232557 : Int) * 10766735858330325625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) - (1 : Rat))) = N3.frac (-142969185477587293304636232557) (174090459844514777315409920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (1103331122327 : Int) * (1183815126942700485744787456 : Int) = (790009763637976808149453125 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.hi) = N3.frac (790009763637976808149453125) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (174090459844514777315409920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2959537817356751214361968640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-142969185477587293304636232557 : Int) * 1183815126942700485744787456 + (790009763637976808149453125 : Int) * 174090459844514777315409920000) * (2959537817356751214361968640000 : Int) = (-455451744024041965805183140969 : Int) * 174090459844514777315409920000 * 1183815126942700485744787456 := rfl
  have hBridge77 : ((q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.hi)) = N3.frac (-455451744024041965805183140969) (2959537817356751214361968640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5919075634713502428723937280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-169206990884 : Int) * 5919075634713502428723937280000 ≤ (-910903488111429431839370875753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4440080736941601726600075804672 rfl
  have hInt80 : (-910903488111429431839370875753 : Int) * 1099511627776 < ((-169206990884 : Int)+1) * 5919075634713502428723937280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1478994897771900702123861475327 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.lo))) = N3.frac (-169206990884) 1099511627776 := root129_rdn_cert (-169206990884 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2959537817356751214361968640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-169206990871 : Int)-1) * 2959537817356751214361968640000 < (-455451744024041965805183140969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530143594728697147812590125055 rfl
  have hInt84 : (-455451744024041965805183140969 : Int) * 1099511627776 ≤ (-169206990871 : Int) * 2959537817356751214361968640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429394222628054066549378514944 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.hi))) = N3.frac (-169206990871) 1099511627776 := root129_rup_cert (-169206990871 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P07.g.lo = N3.frac (-42301747721) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-169206990884 : Int) * 274877906944 = (-42301747721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.lo))) = q11EdgeS004G010082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P07.g.hi = N3.frac (-169206990871) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-169206990871 : Int) * 1099511627776 = (-169206990871 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P07AtanValue.hi))) = q11EdgeS004G010082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P07.l.lo = N3.frac (117173418157) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (117173418157 : Int) * 549755813888 = (117173418157 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.lo) = q11EdgeS004G010082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P07.l.hi = N3.frac (58586709081) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (58586709081 : Int) * 274877906944 = (58586709081 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P07LogValue.hi) = q11EdgeS004G010082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P07.a.lo = N3.frac (1103331122325) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1103331122325 : Int) * 1099511627776 = (1103331122325 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G010082P07AtanValue.lo = q11EdgeS004G010082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P07.a.hi = N3.frac (1103331122327) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1103331122327 : Int) * 1099511627776 = (1103331122327 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G010082P07AtanValue.hi = q11EdgeS004G010082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P07_exact : edge (q11EdgeS004G010082X - pinnedEdge 7) q11EdgeS004G010082Y = q11EdgeS004G010082P07 := by
  rw [q11EdgeS004G010082P07U_exact]
  exact q11EdgeS004G010082P07AtU_exact

end Li2Lean.P0.Q11Data
end
