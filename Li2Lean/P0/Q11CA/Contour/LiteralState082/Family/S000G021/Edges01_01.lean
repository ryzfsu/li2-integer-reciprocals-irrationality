/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G021.Coordinates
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
def q11EdgeS000G021082P01U : Rat := ((317383930717450205783 : Rat) / 156292496729912022500)
def q11EdgeS000G021082P01LogArgument : Rat := ((100767380899742300607458394658069046643089 : Rat) / 24427344534069560246637880590040506250000)
def q11EdgeS000G021082P01AtanArgument : Rat := ((317383930717450205783 : Rat) / 5900967893750000000)
theorem q11EdgeS000G021082P01U_exact : q11EdgeS000G021082X - pinnedEdge 1 = q11EdgeS000G021082P01U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (12 : Int) * 312584993459824045000) * (156292496729912022500 : Int) = (317383930717450205783 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 1) = N3.frac (317383930717450205783) (156292496729912022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P01U = N3.frac (317383930717450205783) (156292496729912022500) := rfl
  have hInt9 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317383930717450205783 : Int) * 156292496729912022500 = (317383930717450205783 : Int) * 156292496729912022500 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 1) = q11EdgeS000G021082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P01LogArgument_exact : q11EdgeS000G021082P01U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P01LogArgument := by
  have hBridge1 : q11EdgeS000G021082P01U = N3.frac (317383930717450205783) (156292496729912022500) := rfl
  have hInt2 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317383930717450205783 : Int) * (317383930717450205783 : Int) * (24427344534069560246637880590040506250000 : Int) = (100732559477659232296169332158069046643089 : Int) * 156292496729912022500 * 156292496729912022500 := rfl
  have hBridge6 : (q11EdgeS000G021082P01U * q11EdgeS000G021082P01U) = N3.frac (100732559477659232296169332158069046643089) (24427344534069560246637880590040506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01U ^ 2) = (q11EdgeS000G021082P01U * q11EdgeS000G021082P01U) := pow_two q11EdgeS000G021082P01U
  have hBridge8 : (q11EdgeS000G021082P01U ^ 2) = N3.frac (100732559477659232296169332158069046643089) (24427344534069560246637880590040506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt10 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360387157500000 : Int) * (2360387157500000 : Int) * (3908375125451129639462060894406481 : Int) = (5571427533290929806250000000000 : Int) * 62516998691964809 * 62516998691964809 := rfl
  have hBridge14 : (q11EdgeS000G021082Y * q11EdgeS000G021082Y) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G021082Y ^ 2) = (q11EdgeS000G021082Y * q11EdgeS000G021082Y) := pow_two q11EdgeS000G021082Y
  have hBridge16 : (q11EdgeS000G021082Y ^ 2) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := hBridge15.trans hBridge14
  have hInt17 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100732559477659232296169332158069046643089 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 24427344534069560246637880590040506250000) * (24427344534069560246637880590040506250000 : Int) = (100767380899742300607458394658069046643089 : Int) * 24427344534069560246637880590040506250000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P01U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (100767380899742300607458394658069046643089) (24427344534069560246637880590040506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P01LogArgument = N3.frac (100767380899742300607458394658069046643089) (24427344534069560246637880590040506250000) := rfl
  have hInt23 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100767380899742300607458394658069046643089 : Int) * 24427344534069560246637880590040506250000 = (100767380899742300607458394658069046643089 : Int) * 24427344534069560246637880590040506250000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P01U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P01AtanArgument_exact : q11EdgeS000G021082P01U / q11EdgeS000G021082Y = q11EdgeS000G021082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P01U = N3.frac (317383930717450205783) (156292496729912022500) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317383930717450205783 : Int) * 62516998691964809 * (5900967893750000000 : Int) = (317383930717450205783 : Int) * 156292496729912022500 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P01U / q11EdgeS000G021082Y) = N3.frac (317383930717450205783) (5900967893750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P01AtanArgument = N3.frac (317383930717450205783) (5900967893750000000) := rfl
  have hInt10 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317383930717450205783 : Int) * 5900967893750000000 = (317383930717450205783 : Int) * 5900967893750000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P01U / q11EdgeS000G021082Y) = q11EdgeS000G021082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P01LogK : Int := 2
def q11EdgeS000G021082P01LogDown : Rat := ((283480739293 : Rat) / 274877906944)
def q11EdgeS000G021082P01LogUp : Rat := ((1133922957173 : Rat) / 1099511627776)
def q11EdgeS000G021082P01LogY : Rat := ((8602832349 : Rat) / 558358646237)
theorem q11EdgeS000G021082P01LogK_exact : logRed q11EdgeS000G021082P01LogArgument = q11EdgeS000G021082P01LogK := by
  have hBridge1 : q11EdgeS000G021082P01LogArgument = N3.frac (100767380899742300607458394658069046643089) (24427344534069560246637880590040506250000) := rfl
  have hInt2 : (24427344534069560246637880590040506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3534707517461116827323718800345192780191 : Int) * 100767380899742300607458394658069046643089 + (14581331928421744806795416558258313814257 : Int) * 24427344534069560246637880590040506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P01LogArgument.num = (100767380899742300607458394658069046643089 : Int) ∧ q11EdgeS000G021082P01LogArgument.den = (24427344534069560246637880590040506250000 : Nat) := N3.canonical hInt2 (-3534707517461116827323718800345192780191) (14581331928421744806795416558258313814257) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100767380899742300607458394658069046643089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100767380899742300607458394658069046643089 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100767380899742300607458394658069046643089 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24427344534069560246637880590040506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24427344534069560246637880590040506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24427344534069560246637880590040506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100767380899742300607458394658069046643089 : Int) * 1 * (97709378136278240986551522360162025000000 : Int) = (100767380899742300607458394658069046643089 : Int) * 24427344534069560246637880590040506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P01LogArgument / pow2z (2 : Int)) = N3.frac (100767380899742300607458394658069046643089) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100767380899742300607458394658069046643089 : Int) * 3 ≤ (4 : Int) * 97709378136278240986551522360162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88535369845886062123830905466440960070733 rfl
  have hBridge42 : (q11EdgeS000G021082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt45 : (2 : Int) * 97709378136278240986551522360162025000000 ≤ (100767380899742300607458394658069046643089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106883386426670419849272139253883089929267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100767380899742300607458394658069046643089 : Int) - (Nat.log2 24427344534069560246637880590040506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G021082P01LogDown_exact : rdn (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK) = q11EdgeS000G021082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogArgument = N3.frac (100767380899742300607458394658069046643089) (24427344534069560246637880590040506250000) := rfl
  have hInt10 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100767380899742300607458394658069046643089 : Int) * 1 * (97709378136278240986551522360162025000000 : Int) = (100767380899742300607458394658069046643089 : Int) * 24427344534069560246637880590040506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK) = N3.frac (100767380899742300607458394658069046643089) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97709378136278240986551522360162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133922957172 : Int) * 97709378136278240986551522360162025000000 ≤ (100767380899742300607458394658069046643089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74083366160736199515916174487461590840064 rfl
  have hInt18 : (100767380899742300607458394658069046643089 : Int) * 1099511627776 < ((1133922957172 : Int)+1) * 97709378136278240986551522360162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23626011975542041470635347872700434159935 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK)) = N3.frac (1133922957172) 1099511627776 := root129_rdn_cert (1133922957172 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P01LogDown = N3.frac (283480739293) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133922957172 : Int) * 274877906944 = (283480739293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK)) = q11EdgeS000G021082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P01LogUp_exact : rup (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK) = q11EdgeS000G021082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogArgument = N3.frac (100767380899742300607458394658069046643089) (24427344534069560246637880590040506250000) := rfl
  have hInt10 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100767380899742300607458394658069046643089 : Int) * 1 * (97709378136278240986551522360162025000000 : Int) = (100767380899742300607458394658069046643089 : Int) * 24427344534069560246637880590040506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK) = N3.frac (100767380899742300607458394658069046643089) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97709378136278240986551522360162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133922957173 : Int)-1) * 97709378136278240986551522360162025000000 < (100767380899742300607458394658069046643089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74083366160736199515916174487461590840063 rfl
  have hInt18 : (100767380899742300607458394658069046643089 : Int) * 1099511627776 ≤ (1133922957173 : Int) * 97709378136278240986551522360162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23626011975542041470635347872700434159936 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK)) = N3.frac (1133922957173) 1099511627776 := root129_rup_cert (1133922957173 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P01LogUp = N3.frac (1133922957173) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133922957173 : Int) * 1099511627776 = (1133922957173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P01LogArgument / pow2z q11EdgeS000G021082P01LogK)) = q11EdgeS000G021082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P01LogY_exact : logCoordinate q11EdgeS000G021082P01LogDown = q11EdgeS000G021082P01LogY := by
  have hBridge1 : q11EdgeS000G021082P01LogDown = N3.frac (283480739293) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((283480739293 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8602832349 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P01LogDown - (1 : Rat)) = N3.frac (8602832349) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((283480739293 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558358646237 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P01LogDown + (1 : Rat)) = N3.frac (558358646237) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8602832349 : Int) * 274877906944 * (558358646237 : Int) = (8602832349 : Int) * 274877906944 * (558358646237 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P01LogDown - (1 : Rat)) / (q11EdgeS000G021082P01LogDown + (1 : Rat))) = N3.frac (8602832349) (558358646237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P01LogDown = ((q11EdgeS000G021082P01LogDown - (1 : Rat)) / (q11EdgeS000G021082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P01LogDown = N3.frac (8602832349) (558358646237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt23 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8602832349 : Int) * 558358646237 = (8602832349 : Int) * 558358646237 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P01LogDown = q11EdgeS000G021082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P01LogH0 : Rat := ((162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404 : Rat) / 161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695)
def q11EdgeS000G021082P01LogH1 : Rat := ((519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527 : Rat) / 1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965)
def q11EdgeS000G021082P01LogH2 : Rat := ((333384808339747401986119971737772758095557291878783164860394655822827424 : Rat) / 1666641390553773069901317945160367398551386731007041765546051271942374495)
def q11EdgeS000G021082P01LogH3 : Rat := ((152766391886877465637563097135878999967331881505 : Rat) / 1069167300104640829145995884771227226562018994171)
def q11EdgeS000G021082P01LogH4 : Rat := ((3430074234623593464582068 : Rat) / 30864673404933916111756731)
def q11EdgeS000G021082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P01LogP1 : Rat := ((74008724425000857801 : Rat) / 311764377827615314260169)
def q11EdgeS000G021082P01LogP2 : Rat := ((5477291291015718550140640979585822555601 : Rat) / 97197027282240075376908716797384293323819908561)
def q11EdgeS000G021082P01LogP3 : Rat := ((405367341752239490946665967825417221346396578952599017093401 : Rat) / 30302570737341328543660326275643043610025213291037123009928204944406809)
def q11EdgeS000G021082P01LogP4 : Rat := ((30000719886636636836585206398104793186288558489183543953923201213408886736471201 : Rat) / 9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721)
def q11EdgeS000G021082P01LogP5 : Rat := ((2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001 : Rat) / 2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849)
def q11EdgeS000G021082P01LogP6 : Rat := ((164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801 : Rat) / 918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481)
theorem q11EdgeS000G021082P01LogH6_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 6 0 = q11EdgeS000G021082P01LogH6 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P01LogH5_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 5 1 = q11EdgeS000G021082P01LogH5 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74008724425000857801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311764377827615314260169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH6)) = q11EdgeS000G021082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 5 0 q11EdgeS000G021082P01LogH6 q11EdgeS000G021082P01LogH5 q11EdgeS000G021082P01LogH6_exact hBridge32
theorem q11EdgeS000G021082P01LogH4_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 4 2 = q11EdgeS000G021082P01LogH4 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH4 = N3.frac (3430074234623593464582068) (30864673404933916111756731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3429408156103768456861859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74008724425000857801 : Int) * (1 : Int) * (3429408156103768456861859 : Int) = (74008724425000857801 : Int) * 311764377827615314260169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH5) = N3.frac (74008724425000857801) (3429408156103768456861859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3429408156103768456861859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30864673404933916111756731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3429408156103768456861859 + (74008724425000857801 : Int) * 9) * (30864673404933916111756731 : Int) = (3430074234623593464582068 : Int) * 9 * 3429408156103768456861859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH5)) = N3.frac (3430074234623593464582068) (30864673404933916111756731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30864673404933916111756731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30864673404933916111756731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3430074234623593464582068 : Int) * 30864673404933916111756731 = (3430074234623593464582068 : Int) * 30864673404933916111756731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH5)) = q11EdgeS000G021082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 4 1 q11EdgeS000G021082P01LogH5 q11EdgeS000G021082P01LogH4 q11EdgeS000G021082P01LogH5_exact hBridge32
theorem q11EdgeS000G021082P01LogH3_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 3 3 = q11EdgeS000G021082P01LogH3 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH3 = N3.frac (152766391886877465637563097135878999967331881505) (1069167300104640829145995884771227226562018994171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P01LogH4 = N3.frac (3430074234623593464582068) (30864673404933916111756731) := rfl
  have hInt19 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30864673404933916111756731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1069167300104640829145995884771227226562018994171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74008724425000857801 : Int) * (3430074234623593464582068 : Int) * (1069167300104640829145995884771227226562018994171 : Int) = (28206157643061473849399311417967601329168052 : Int) * 311764377827615314260169 * 30864673404933916111756731 := rfl
  have hBridge23 : ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH4) = N3.frac (28206157643061473849399311417967601329168052) (1069167300104640829145995884771227226562018994171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1069167300104640829145995884771227226562018994171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1069167300104640829145995884771227226562018994171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1069167300104640829145995884771227226562018994171 + (28206157643061473849399311417967601329168052 : Int) * 7) * (1069167300104640829145995884771227226562018994171 : Int) = (152766391886877465637563097135878999967331881505 : Int) * 7 * 1069167300104640829145995884771227226562018994171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH4)) = N3.frac (152766391886877465637563097135878999967331881505) (1069167300104640829145995884771227226562018994171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1069167300104640829145995884771227226562018994171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1069167300104640829145995884771227226562018994171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152766391886877465637563097135878999967331881505 : Int) * 1069167300104640829145995884771227226562018994171 = (152766391886877465637563097135878999967331881505 : Int) * 1069167300104640829145995884771227226562018994171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH4)) = q11EdgeS000G021082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 3 2 q11EdgeS000G021082P01LogH4 q11EdgeS000G021082P01LogH3 q11EdgeS000G021082P01LogH4_exact hBridge32
theorem q11EdgeS000G021082P01LogH2_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 2 4 = q11EdgeS000G021082P01LogH2 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH2 = N3.frac (333384808339747401986119971737772758095557291878783164860394655822827424) (1666641390553773069901317945160367398551386731007041765546051271942374495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P01LogH3 = N3.frac (152766391886877465637563097135878999967331881505) (1069167300104640829145995884771227226562018994171) := rfl
  have hInt19 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1069167300104640829145995884771227226562018994171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333328278110754613980263589032073479710277346201408353109210254388474899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74008724425000857801 : Int) * (152766391886877465637563097135878999967331881505 : Int) * (333328278110754613980263589032073479710277346201408353109210254388474899 : Int) = (11306045798557601171276541139855677055989135474962350236880286870505 : Int) * 311764377827615314260169 * 1069167300104640829145995884771227226562018994171 := rfl
  have hBridge23 : ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH3) = N3.frac (11306045798557601171276541139855677055989135474962350236880286870505) (333328278110754613980263589032073479710277346201408353109210254388474899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333328278110754613980263589032073479710277346201408353109210254388474899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1666641390553773069901317945160367398551386731007041765546051271942374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 333328278110754613980263589032073479710277346201408353109210254388474899 + (11306045798557601171276541139855677055989135474962350236880286870505 : Int) * 5) * (1666641390553773069901317945160367398551386731007041765546051271942374495 : Int) = (333384808339747401986119971737772758095557291878783164860394655822827424 : Int) * 5 * 333328278110754613980263589032073479710277346201408353109210254388474899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH3)) = N3.frac (333384808339747401986119971737772758095557291878783164860394655822827424) (1666641390553773069901317945160367398551386731007041765546051271942374495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1666641390553773069901317945160367398551386731007041765546051271942374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1666641390553773069901317945160367398551386731007041765546051271942374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333384808339747401986119971737772758095557291878783164860394655822827424 : Int) * 1666641390553773069901317945160367398551386731007041765546051271942374495 = (333384808339747401986119971737772758095557291878783164860394655822827424 : Int) * 1666641390553773069901317945160367398551386731007041765546051271942374495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH3)) = q11EdgeS000G021082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 2 3 q11EdgeS000G021082P01LogH3 q11EdgeS000G021082P01LogH2 q11EdgeS000G021082P01LogH3_exact hBridge32
theorem q11EdgeS000G021082P01LogH1_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 1 5 = q11EdgeS000G021082P01LogH1 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH1 = N3.frac (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527) (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P01LogH2 = N3.frac (333384808339747401986119971737772758095557291878783164860394655822827424) (1666641390553773069901317945160367398551386731007041765546051271942374495) := rfl
  have hInt19 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1666641390553773069901317945160367398551386731007041765546051271942374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (519599416187748684339327797721949893121372020060373658879986881030052618323402885954992059989655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74008724425000857801 : Int) * (333384808339747401986119971737772758095557291878783164860394655822827424 : Int) * (519599416187748684339327797721949893121372020060373658879986881030052618323402885954992059989655 : Int) = (24673384407898093225522429306990783512864164064665820879622822591611956858544790677187134624 : Int) * 311764377827615314260169 * 1666641390553773069901317945160367398551386731007041765546051271942374495 := rfl
  have hBridge23 : ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH2) = N3.frac (24673384407898093225522429306990783512864164064665820879622822591611956858544790677187134624) (519599416187748684339327797721949893121372020060373658879986881030052618323402885954992059989655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (519599416187748684339327797721949893121372020060373658879986881030052618323402885954992059989655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 519599416187748684339327797721949893121372020060373658879986881030052618323402885954992059989655 + (24673384407898093225522429306990783512864164064665820879622822591611956858544790677187134624 : Int) * 3) * (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 : Int) = (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527 : Int) * 3 * 519599416187748684339327797721949893121372020060373658879986881030052618323402885954992059989655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH2)) = N3.frac (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527) (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527 : Int) * 1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 = (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527 : Int) * 1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH2)) = q11EdgeS000G021082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 1 4 q11EdgeS000G021082P01LogH2 q11EdgeS000G021082P01LogH1 q11EdgeS000G021082P01LogH2_exact hBridge32
theorem q11EdgeS000G021082P01LogH0_exact : hsum (q11EdgeS000G021082P01LogY ^ 2) 0 6 = q11EdgeS000G021082P01LogH0 := by
  have hBridge1 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt2 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge6 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge8 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P01LogH0 = N3.frac (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404) (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P01LogH1 = N3.frac (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527) (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965) := rfl
  have hInt19 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74008724425000857801 : Int) * (519673436340972378619004365009870865471910612552567656342625749497827454193978520327023621393527 : Int) * (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) = (12820122713717416960714674280111665682703396644958066058274950226860657518117337263713329041715929754328809996284709 : Int) * 311764377827615314260169 * 1558798248563246053017983393165849679364116060181120976639960643090157854970208657864976179968965 := rfl
  have hBridge23 : ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH1) = N3.frac (12820122713717416960714674280111665682703396644958066058274950226860657518117337263713329041715929754328809996284709) (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 + (12820122713717416960714674280111665682703396644958066058274950226860657518117337263713329041715929754328809996284709 : Int) * 1) * (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) = (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404 : Int) * 1 * 161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH1)) = N3.frac (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404) (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404 : Int) * 161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 = (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404 : Int) * 161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P01LogY ^ 2) * q11EdgeS000G021082P01LogH1)) = q11EdgeS000G021082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 0 5 q11EdgeS000G021082P01LogH1 q11EdgeS000G021082P01LogH0 q11EdgeS000G021082P01LogH1_exact hBridge32
theorem q11EdgeS000G021082P01LogP0_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P01LogP0 := by
  have hBridge1 : q11EdgeS000G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P01LogP1_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P01LogP1 := by
  have hBridge1 : q11EdgeS000G021082P01LogP1 = N3.frac (74008724425000857801) (311764377827615314260169) := rfl
  have hBridge2 : q11EdgeS000G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt4 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge8 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge10 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74008724425000857801 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 1 * 311764377827615314260169 := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogP0 * (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74008724425000857801 : Int) * 311764377827615314260169 = (74008724425000857801 : Int) * 311764377827615314260169 := rfl
  have hBridge19 : (q11EdgeS000G021082P01LogP0 * (q11EdgeS000G021082P01LogY ^ 2)) = q11EdgeS000G021082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 0 q11EdgeS000G021082P01LogP0 q11EdgeS000G021082P01LogP1 q11EdgeS000G021082P01LogP0_exact hBridge19
theorem q11EdgeS000G021082P01LogP2_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P01LogP2 := by
  have hBridge1 : q11EdgeS000G021082P01LogP2 = N3.frac (5477291291015718550140640979585822555601) (97197027282240075376908716797384293323819908561) := rfl
  have hBridge2 : q11EdgeS000G021082P01LogP1 = N3.frac (74008724425000857801) (311764377827615314260169) := rfl
  have hBridge3 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt4 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge8 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge10 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge9.trans hBridge8
  have hInt11 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97197027282240075376908716797384293323819908561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74008724425000857801 : Int) * (74008724425000857801 : Int) * (97197027282240075376908716797384293323819908561 : Int) = (5477291291015718550140640979585822555601 : Int) * 311764377827615314260169 * 311764377827615314260169 := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogP1 * (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (5477291291015718550140640979585822555601) (97197027282240075376908716797384293323819908561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97197027282240075376908716797384293323819908561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97197027282240075376908716797384293323819908561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5477291291015718550140640979585822555601 : Int) * 97197027282240075376908716797384293323819908561 = (5477291291015718550140640979585822555601 : Int) * 97197027282240075376908716797384293323819908561 := rfl
  have hBridge19 : (q11EdgeS000G021082P01LogP1 * (q11EdgeS000G021082P01LogY ^ 2)) = q11EdgeS000G021082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 1 q11EdgeS000G021082P01LogP1 q11EdgeS000G021082P01LogP2 q11EdgeS000G021082P01LogP1_exact hBridge19
theorem q11EdgeS000G021082P01LogP3_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P01LogP3 := by
  have hBridge1 : q11EdgeS000G021082P01LogP3 = N3.frac (405367341752239490946665967825417221346396578952599017093401) (30302570737341328543660326275643043610025213291037123009928204944406809) := rfl
  have hBridge2 : q11EdgeS000G021082P01LogP2 = N3.frac (5477291291015718550140640979585822555601) (97197027282240075376908716797384293323819908561) := rfl
  have hBridge3 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt4 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge8 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge10 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge9.trans hBridge8
  have hInt11 : (97197027282240075376908716797384293323819908561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30302570737341328543660326275643043610025213291037123009928204944406809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5477291291015718550140640979585822555601 : Int) * (74008724425000857801 : Int) * (30302570737341328543660326275643043610025213291037123009928204944406809 : Int) = (405367341752239490946665967825417221346396578952599017093401 : Int) * 97197027282240075376908716797384293323819908561 * 311764377827615314260169 := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogP2 * (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (405367341752239490946665967825417221346396578952599017093401) (30302570737341328543660326275643043610025213291037123009928204944406809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30302570737341328543660326275643043610025213291037123009928204944406809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30302570737341328543660326275643043610025213291037123009928204944406809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405367341752239490946665967825417221346396578952599017093401 : Int) * 30302570737341328543660326275643043610025213291037123009928204944406809 = (405367341752239490946665967825417221346396578952599017093401 : Int) * 30302570737341328543660326275643043610025213291037123009928204944406809 := rfl
  have hBridge19 : (q11EdgeS000G021082P01LogP2 * (q11EdgeS000G021082P01LogY ^ 2)) = q11EdgeS000G021082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 2 q11EdgeS000G021082P01LogP2 q11EdgeS000G021082P01LogP3 q11EdgeS000G021082P01LogP2_exact hBridge19
theorem q11EdgeS000G021082P01LogP4_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P01LogP4 := by
  have hBridge1 : q11EdgeS000G021082P01LogP4 = N3.frac (30000719886636636836585206398104793186288558489183543953923201213408886736471201) (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721) := rfl
  have hBridge2 : q11EdgeS000G021082P01LogP3 = N3.frac (405367341752239490946665967825417221346396578952599017093401) (30302570737341328543660326275643043610025213291037123009928204944406809) := rfl
  have hBridge3 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt4 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge8 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge10 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge9.trans hBridge8
  have hInt11 : (30302570737341328543660326275643043610025213291037123009928204944406809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405367341752239490946665967825417221346396578952599017093401 : Int) * (74008724425000857801 : Int) * (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 : Int) = (30000719886636636836585206398104793186288558489183543953923201213408886736471201 : Int) * 30302570737341328543660326275643043610025213291037123009928204944406809 * 311764377827615314260169 := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogP3 * (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (30000719886636636836585206398104793186288558489183543953923201213408886736471201) (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30000719886636636836585206398104793186288558489183543953923201213408886736471201 : Int) * 9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 = (30000719886636636836585206398104793186288558489183543953923201213408886736471201 : Int) * 9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 := rfl
  have hBridge19 : (q11EdgeS000G021082P01LogP3 * (q11EdgeS000G021082P01LogY ^ 2)) = q11EdgeS000G021082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 3 q11EdgeS000G021082P01LogP3 q11EdgeS000G021082P01LogP4 q11EdgeS000G021082P01LogP3_exact hBridge19
theorem q11EdgeS000G021082P01LogP5_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P01LogP5 := by
  have hBridge1 : q11EdgeS000G021082P01LogP5 = N3.frac (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001) (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849) := rfl
  have hBridge2 : q11EdgeS000G021082P01LogP4 = N3.frac (30000719886636636836585206398104793186288558489183543953923201213408886736471201) (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721) := rfl
  have hBridge3 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt4 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge8 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge10 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge9.trans hBridge8
  have hInt11 : (9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30000719886636636836585206398104793186288558489183543953923201213408886736471201 : Int) * (74008724425000857801 : Int) * (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 : Int) = (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001 : Int) * 9447262112504521533442323594944543511297673092006793797817943291455502151334597926454401090721 * 311764377827615314260169 := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogP4 * (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001) (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001 : Int) * 2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 = (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001 : Int) * 2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 := rfl
  have hBridge19 : (q11EdgeS000G021082P01LogP4 * (q11EdgeS000G021082P01LogY ^ 2)) = q11EdgeS000G021082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 4 q11EdgeS000G021082P01LogP4 q11EdgeS000G021082P01LogP5 q11EdgeS000G021082P01LogP4_exact hBridge19
theorem q11EdgeS000G021082P01LogP6_exact : (q11EdgeS000G021082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P01LogP6 := by
  have hBridge1 : q11EdgeS000G021082P01LogP6 = N3.frac (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801) (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481) := rfl
  have hBridge2 : q11EdgeS000G021082P01LogP5 = N3.frac (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001) (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849) := rfl
  have hBridge3 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hInt4 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge8 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge10 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge9.trans hBridge8
  have hInt11 : (2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2220315010641733830395157775142799540822281114446179239242537676350191132601458775114235856732689001 : Int) * (74008724425000857801 : Int) * (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 : Int) = (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801 : Int) * 2945319794679374867695348332878104963102904591141574952445532899470619239009626059285693496133632119123717978765791849 * 311764377827615314260169 := rfl
  have hBridge15 : (q11EdgeS000G021082P01LogP5 * (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801) (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801 : Int) * 918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 = (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801 : Int) * 918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 := rfl
  have hBridge19 : (q11EdgeS000G021082P01LogP5 * (q11EdgeS000G021082P01LogY ^ 2)) = q11EdgeS000G021082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01LogY ^ 2) 5 q11EdgeS000G021082P01LogP5 q11EdgeS000G021082P01LogP6 q11EdgeS000G021082P01LogP5_exact hBridge19
def q11EdgeS000G021082P01LogPositive : QI := ⟨((1558130592607 : Rat) / 1099511627776), ((1558130592609 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P01LogPositive_exact : logPos q11EdgeS000G021082P01LogArgument q11EdgeS000G021082P01LogK = q11EdgeS000G021082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P01LogArgument q11EdgeS000G021082P01LogK q11EdgeS000G021082P01LogDown q11EdgeS000G021082P01LogUp q11EdgeS000G021082P01LogY q11EdgeS000G021082P01LogH0 q11EdgeS000G021082P01LogP6 q11EdgeS000G021082P01LogPositive
    q11EdgeS000G021082P01LogDown_exact q11EdgeS000G021082P01LogUp_exact q11EdgeS000G021082P01LogY_exact q11EdgeS000G021082P01LogH0_exact q11EdgeS000G021082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01LogDown = N3.frac (283480739293) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G021082P01LogUp = N3.frac (1133922957173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P01LogY = N3.frac (8602832349) (558358646237) := rfl
  have hBridge7 : q11EdgeS000G021082P01LogH0 = N3.frac (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404) (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695) := rfl
  have hBridge8 : q11EdgeS000G021082P01LogP6 = N3.frac (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801) (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (283480739293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283480739292 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (558358646237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558358646236 rfl
  have hInt15 : (0 : Int) * 558358646237 ≤ (8602832349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8602832349 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G021082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8602832349 : Int) * (162005408830079335140204872982575884636342455909431580450562584421110918803047550597976855616391482481558817642114836404 : Int) * (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) = (1393705371796376748580566931781939933696818980739764214502295796506976450795969828069489587449994980140420992357777419389174032996 : Int) * 558358646237 * 161992588707365617723244158308295772970659752512786622384504309470884058145529433260713142287349766551804488832118551695 := rfl
  have hBridge21 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0) = N3.frac (1393705371796376748580566931781939933696818980739764214502295796506976450795969828069489587449994980140420992357777419389174032996) (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1393705371796376748580566931781939933696818980739764214502295796506976450795969828069489587449994980140420992357777419389174032996 : Int) * (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) = (2787410743592753497161133863563879867393637961479528429004591593013952901591939656138979174899989960280841984715554838778348065992 : Int) * 1 * 90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) = N3.frac (2787410743592753497161133863563879867393637961479528429004591593013952901591939656138979174899989960280841984715554838778348065992) (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (512710478055103946431689413407662199272844585293684051252678558446834325189659356619608267859439412421150306428460186478393781237376987366651253439033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8602832349 : Int) * (164322681759276926046351364124861013036467416167518082704819369673678736816841306710731266079322112930869690582357746801 : Int) * (512710478055103946431689413407662199272844585293684051252678558446834325189659356619608267859439412421150306428460186478393781237376987366651253439033997 : Int) = (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * 558358646237 * 918245793291574987846764964911063457570105479927625321503181948131918429149558989565933554707260967094489044998268519359157809386292885562481 := rfl
  have hBridge31 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) = N3.frac (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549) (512710478055103946431689413407662199272844585293684051252678558446834325189659356619608267859439412421150306428460186478393781237376987366651253439033997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (558358646237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8602832349 : Int) * (8602832349 : Int) * (311764377827615314260169 : Int) = (74008724425000857801 : Int) * 558358646237 * 558358646237 := rfl
  have hBridge36 : (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) = N3.frac (74008724425000857801) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G021082P01LogY ^ 2) = (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogY) := pow_two q11EdgeS000G021082P01LogY
  have hBridge38 : (q11EdgeS000G021082P01LogY ^ 2) = N3.frac (74008724425000857801) (311764377827615314260169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 311764377827615314260169 - (74008724425000857801 : Int) * 1) * (311764377827615314260169 : Int) = (311690369103190313402368 : Int) * 1 * 311764377827615314260169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2)) = N3.frac (311690369103190313402368) (311764377827615314260169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (512710478055103946431689413407662199272844585293684051252678558446834325189659356619608267859439412421150306428460186478393781237376987366651253439033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (311764377827615314260169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (512588767394172787414620572323258451179000008229471945913058613094601109915258080727403807066892494576389280439257074981074790046166723397660922435600384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311690369103190313402368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * 311764377827615314260169 * (512588767394172787414620572323258451179000008229471945913058613094601109915258080727403807066892494576389280439257074981074790046166723397660922435600384 : Int) = (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * 512710478055103946431689413407662199272844585293684051252678558446834325189659356619608267859439412421150306428460186478393781237376987366651253439033997 * (311690369103190313402368 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))) = N3.frac (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549) (512588767394172787414620572323258451179000008229471945913058613094601109915258080727403807066892494576389280439257074981074790046166723397660922435600384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (512588767394172787414620572323258451179000008229471945913058613094601109915258080727403807066892494576389280439257074981074790046166723397660922435600384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * (256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 : Int) = (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * 1 * 512588767394172787414620572323258451179000008229471945913058613094601109915258080727403807066892494576389280439257074981074790046166723397660922435600384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2)))) = N3.frac (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549) (256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G021082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G021082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G021082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G021082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133922957173 : Int) * 274877906944 - (283480739293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G021082P01LogUp - q11EdgeS000G021082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133922957172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (283480739293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1133922957172 : Int) = (1 : Int) * 1099511627776 * (283480739293 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G021082P01LogUp - q11EdgeS000G021082P01LogDown) / q11EdgeS000G021082P01LogDown) = N3.frac (1) (1133922957172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2787410743592753497161133863563879867393637961479528429004591593013952901591939656138979174899989960280841984715554838778348065992 : Int) * 256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 - (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * 90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715) * (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) = (434404541756311755734251314960698989763327381175211356177920281850149920584833689851990415189265632585510353060870219664568783260240233452104873382929333 : Int) * 90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 * 256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) = N3.frac (434404541756311755734251314960698989763327381175211356177920281850149920584833689851990415189265632585510353060870219664568783260240233452104873382929333) (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G021082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((434404541756311755734251314960698989763327381175211356177920281850149920584833689851990415189265632585510353060870219664568783260240233452104873382929333 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560) * (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 : Int) = (1905047872694452172781070400712285403484668110038551852268931176016091238449647933055654666809946227671962079111404640528258998584887095546935580066570123844842508805029 : Int) * 14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogK : Rat) * L2.lo)) = N3.frac (1905047872694452172781070400712285403484668110038551852268931176016091238449647933055654666809946227671962079111404640528258998584887095546935580066570123844842508805029) (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2787410743592753497161133863563879867393637961479528429004591593013952901591939656138979174899989960280841984715554838778348065992 : Int) * 256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 + (1413640482313139770240832188713632398079032604490370164935477491630513010921379681370509721272918673112716974845527872870394065549 : Int) * 90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715) * (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) = (434404541756311755734406815413753435138053872715969855741708975436643861302976592376069771620466984350461109130210240718611182127473241518120616730139723 : Int) * 90449962531071800062549862360838543882487075333780997507055547122455320473722607089089630804758973302383537913801499689113301721715 * 256294383697086393707310286161629225589500004114735972956529306547300554957629040363701903533446247288194640219628537490537395023083361698830461217800192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) = N3.frac (434404541756311755734406815413753435138053872715969855741708975436643861302976592376069771620466984350461109130210240718611182127473241518120616730139723) (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133922957172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((434404541756311755734406815413753435138053872715969855741708975436643861302976592376069771620466984350461109130210240718611182127473241518120616730139723 : Int) * 1133922957172 + (1 : Int) * 14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560) * (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) = (434404541768743103926258935896841512360745165423539227124149860822853816635659232653056582014818911477474035578091021972644894389889107058387702107184203 : Int) * 14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 * 1133922957172 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogUp - q11EdgeS000G021082P01LogDown) / q11EdgeS000G021082P01LogDown)) = N3.frac (434404541768743103926258935896841512360745165423539227124149860822853816635659232653056582014818911477474035578091021972644894389889107058387702107184203) (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G021082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((434404541768743103926258935896841512360745165423539227124149860822853816635659232653056582014818911477474035578091021972644894389889107058387702107184203 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560) * (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 : Int) = (1905047872695637718532661129771773893198834933971781974430898890270978328472311408714192457859034941635658643967542859361207446914222118733642308255732763442436898790491 : Int) * 14096191103339751653902065738889607407422500226310478512609111860101530522669597220003604694339543600850705212079569561979556726269584893435675366979010560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogUp - q11EdgeS000G021082P01LogDown) / q11EdgeS000G021082P01LogDown)) + ((q11EdgeS000G021082P01LogK : Rat) * L2.hi)) = N3.frac (1905047872695637718532661129771773893198834933971781974430898890270978328472311408714192457859034941635658643967542859361207446914222118733642308255732763442436898790491) (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558130592607 : Int) * 1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 ≤ (1905047872694452172781070400712285403484668110038551852268931176016091238449647933055654666809946227671962079111404640528258998584887095546935580066570123844842508805029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125913661210457592162427702016186442777304304003563366666105751601812587412678619263214391561485025677676926975039076617048510846428315082147423300698518577048404885504 rfl
  have hInt114 : (1905047872694452172781070400712285403484668110038551852268931176016091238449647933055654666809946227671962079111404640528258998584887095546935580066570123844842508805029 : Int) * 1099511627776 < ((1558130592607 : Int)+1) * 1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218403880230482468825241836375843072243304619556624784942276650827914063079951120498481917942026746559214362934282666583211339299825737407674522555301481422951595114495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogK : Rat) * L2.lo))) = N3.frac (1558130592607) 1099511627776 := root129_rdn_cert (1558130592607 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558130592609 : Int)-1) * 1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 < (1905047872695637718532661129771773893198834933971781974430898890270978328472311408714192457859034941635658643967542859361207446914222118733642308255732763442436898790491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85117458903961380723533027183554478198541736343829034606666663078652789300689067896412693712444248552873891326164777497367736362791738589724183800539865298125000278015 rfl
  have hInt118 : (1905047872695637718532661129771773893198834933971781974430898890270978328472311408714192457859034941635658643967542859361207446914222118733642308255732763442436898790491 : Int) * 1099511627776 ≤ (1558130592609 : Int) * 1344317541440940060987669538392029515020608923560188151608382402429726650492629739761696309503511772236891289909321743200259850146254052489821945856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259200082536978680264136511208475036822067187216359117001715739351073861191940671865283615791067523684017398583156965702892113783462313900097762055460134701874999721984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogUp - q11EdgeS000G021082P01LogDown) / q11EdgeS000G021082P01LogDown)) + ((q11EdgeS000G021082P01LogK : Rat) * L2.hi))) = N3.frac (1558130592609) 1099511627776 := root129_rup_cert (1558130592609 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G021082P01LogPositive.lo = N3.frac (1558130592607) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G021082P01LogPositive.hi = N3.frac (1558130592609) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558130592607 : Int) * 1099511627776 = (1558130592607 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogK : Rat) * L2.lo))) = q11EdgeS000G021082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558130592609 : Int) * 1099511627776 = (1558130592609 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P01LogY * q11EdgeS000G021082P01LogP6) / ((1 : Rat) - (q11EdgeS000G021082P01LogY ^ 2))))) + ((q11EdgeS000G021082P01LogUp - q11EdgeS000G021082P01LogDown) / q11EdgeS000G021082P01LogDown)) + ((q11EdgeS000G021082P01LogK : Rat) * L2.hi))) = q11EdgeS000G021082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G021082P01LogValue : QI := ⟨((1558130592607 : Rat) / 1099511627776), ((1558130592609 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P01LogValue_exact : logI q11EdgeS000G021082P01LogArgument = q11EdgeS000G021082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P01LogArgument q11EdgeS000G021082P01LogK q11EdgeS000G021082P01LogPositive q11EdgeS000G021082P01LogValue q11EdgeS000G021082P01LogK_exact q11EdgeS000G021082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01LogArgument = N3.frac (100767380899742300607458394658069046643089) (24427344534069560246637880590040506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24427344534069560246637880590040506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24427344534069560246637880590040506249999 rfl
  have hInt7 : (0 : Int) * 24427344534069560246637880590040506250000 < (100767380899742300607458394658069046643089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100767380899742300607458394658069046643088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P01LogPositive.lo = N3.frac (1558130592607) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P01LogPositive.hi = N3.frac (1558130592609) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082P01LogValue.lo = N3.frac (1558130592607) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P01LogValue.hi = N3.frac (1558130592609) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558130592607 : Int) * 1099511627776 = (1558130592607 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P01LogPositive.lo = q11EdgeS000G021082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558130592609 : Int) * 1099511627776 = (1558130592609 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082P01LogPositive.hi = q11EdgeS000G021082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P01AtanMagnitude : Rat := ((317383930717450205783 : Rat) / 5900967893750000000)
def q11EdgeS000G021082P01AtanReduced : Rat := ((5900967893750000000 : Rat) / 317383930717450205783)
def q11EdgeS000G021082P01AtanRatio : Rat := ((5900967893750000000 : Rat) / 317383930717450205783)
def q11EdgeS000G021082P01AtanDown : Rat := ((10221347375 : Rat) / 549755813888)
def q11EdgeS000G021082P01AtanUp : Rat := ((20442694751 : Rat) / 1099511627776)
def q11EdgeS000G021082P01AtanIndex : Nat := 0
theorem q11EdgeS000G021082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P01AtanArgument = q11EdgeS000G021082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P01AtanArgument = N3.frac (317383930717450205783) (5900967893750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt5 : (0 : Int) * 5900967893750000000 ≤ (317383930717450205783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317383930717450205783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P01AtanMagnitude = N3.frac (317383930717450205783) (5900967893750000000) := rfl
  have hInt8 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317383930717450205783 : Int) * 5900967893750000000 = (317383930717450205783 : Int) * 5900967893750000000 := rfl
  have hBridge11 : q11EdgeS000G021082P01AtanArgument = q11EdgeS000G021082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P01AtanMagnitude = q11EdgeS000G021082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P01AtanMagnitude = N3.frac (317383930717450205783) (5900967893750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt5 : (1 : Int) * 5900967893750000000 < (317383930717450205783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311482962823700205782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5900967893750000000 * (317383930717450205783 : Int) = (5900967893750000000 : Int) * 1 * (317383930717450205783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P01AtanMagnitude) = N3.frac (5900967893750000000) (317383930717450205783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P01AtanReduced = N3.frac (5900967893750000000) (317383930717450205783) := rfl
  have hInt14 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5900967893750000000 : Int) * 317383930717450205783 = (5900967893750000000 : Int) * 317383930717450205783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P01AtanMagnitude) = q11EdgeS000G021082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P01AtanIndex_exact : atIdx q11EdgeS000G021082P01AtanReduced = q11EdgeS000G021082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P01AtanReduced = N3.frac (5900967893750000000) (317383930717450205783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317383930717450205783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317383930717450205782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5900967893750000000 : Int) * 8 < (1 : Int) * 317383930717450205783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270176187567450205782 rfl
  have hBridge13 : q11EdgeS000G021082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P01AtanIndex]
theorem q11EdgeS000G021082P01AtanRatio_exact : (q11EdgeS000G021082P01AtanReduced - (q11EdgeS000G021082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P01AtanReduced * ((q11EdgeS000G021082P01AtanIndex : Rat) / 4)) = q11EdgeS000G021082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P01AtanReduced = N3.frac (5900967893750000000) (317383930717450205783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5900967893750000000 : Int) * 1 - (0 : Int) * 317383930717450205783) * (317383930717450205783 : Int) = (5900967893750000000 : Int) * 317383930717450205783 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P01AtanReduced - ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5900967893750000000) (317383930717450205783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5900967893750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317383930717450205783 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P01AtanReduced * ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P01AtanReduced * ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5900967893750000000 : Int) * 1 * (317383930717450205783 : Int) = (5900967893750000000 : Int) * 317383930717450205783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P01AtanReduced - ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P01AtanReduced * ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5900967893750000000) (317383930717450205783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P01AtanRatio = N3.frac (5900967893750000000) (317383930717450205783) := rfl
  have hInt35 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317383930717450205783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5900967893750000000 : Int) * 317383930717450205783 = (5900967893750000000 : Int) * 317383930717450205783 := rfl
  have hBridge38 : ((q11EdgeS000G021082P01AtanReduced - ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P01AtanReduced * ((q11EdgeS000G021082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P01AtanDown_exact : rdn q11EdgeS000G021082P01AtanRatio = q11EdgeS000G021082P01AtanDown := by
  have hBridge1 : q11EdgeS000G021082P01AtanRatio = N3.frac (5900967893750000000) (317383930717450205783) := rfl
  have hInt2 : 0 < (317383930717450205783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20442694750 : Int) * 317383930717450205783 ≤ (5900967893750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98993661653446260750 rfl
  have hInt4 : (5900967893750000000 : Int) * 1099511627776 < ((20442694750 : Int)+1) * 317383930717450205783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218390269064003945032 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P01AtanRatio) = N3.frac (20442694750) 1099511627776 := root129_rdn_cert (20442694750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20442694750 : Int) * 549755813888 = (10221347375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P01AtanRatio) = q11EdgeS000G021082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P01AtanUp_exact : rup q11EdgeS000G021082P01AtanRatio = q11EdgeS000G021082P01AtanUp := by
  have hBridge1 : q11EdgeS000G021082P01AtanRatio = N3.frac (5900967893750000000) (317383930717450205783) := rfl
  have hInt2 : 0 < (317383930717450205783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20442694751 : Int)-1) * 317383930717450205783 < (5900967893750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98993661653446260749 rfl
  have hInt4 : (5900967893750000000 : Int) * 1099511627776 ≤ (20442694751 : Int) * 317383930717450205783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218390269064003945033 rfl
  have hBridge5 : (rup q11EdgeS000G021082P01AtanRatio) = N3.frac (20442694751) 1099511627776 := root129_rup_cert (20442694751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P01AtanUp = N3.frac (20442694751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20442694751 : Int) * 1099511627776 = (20442694751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P01AtanRatio) = q11EdgeS000G021082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P01AtanH0 : Rat := ((1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G021082P01AtanH1 : Rat := ((1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G021082P01AtanH2 : Rat := ((19126918241688429310032523507019684933013537993355693248983058704168601637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G021082P01AtanH3 : Rat := ((9040610723111857505381515083355639218606497719039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G021082P01AtanH4 : Rat := ((3323605720460786455926359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G021082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P01AtanP1 : Rat := ((104475942160419390625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G021082P01AtanP2 : Rat := ((10915222490307297926960068388496337890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G021082P01AtanP3 : Rat := ((1140378153565454160825192043705836794264248128208160400390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G021082P01AtanP4 : Rat := ((119142082012910250587064263628020524778906225407858509868857679426670074462890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G021082P01AtanP5 : Rat := ((12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G021082P01AtanP6 : Rat := ((1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G021082P01AtanH6_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 6 0 = q11EdgeS000G021082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P01AtanH5_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 5 1 = q11EdgeS000G021082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-104475942160419390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH6)) = q11EdgeS000G021082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P01AtanDown ^ 2) 5 0 q11EdgeS000G021082P01AtanH6 q11EdgeS000G021082P01AtanH5 q11EdgeS000G021082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b7bbb69282eea0e : q11EdgeS000G021082P01AtanH4 = N3.frac (3323605720460786455926359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanH4_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 4 2 = q11EdgeS000G021082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH4 = N3.frac (3323605720460786455926359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b7bbb69282eea0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104475942160419390625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-104475942160419390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH5) = N3.frac (-104475942160419390625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-104475942160419390625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323605720460786455926359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH5)) = N3.frac (3323605720460786455926359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323605720460786455926359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323605720460786455926359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH5)) = q11EdgeS000G021082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P01AtanDown ^ 2) 4 1 q11EdgeS000G021082P01AtanH5 q11EdgeS000G021082P01AtanH4 q11EdgeS000G021082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f9d1f1d709f554ec : q11EdgeS000G021082P01AtanH3 = N3.frac (9040610723111857505381515083355639218606497719039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanH3_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 3 3 = q11EdgeS000G021082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH3 = N3.frac (9040610723111857505381515083355639218606497719039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f9d1f1d709f554ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P01AtanH4 = N3.frac (3323605720460786455926359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b7bbb69282eea0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-104475942160419390625 : Int) * (3323605720460786455926359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-347236839014900143397831296623137930654984375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH4) = N3.frac (-347236839014900143397831296623137930654984375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-347236839014900143397831296623137930654984375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040610723111857505381515083355639218606497719039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH4)) = N3.frac (9040610723111857505381515083355639218606497719039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040610723111857505381515083355639218606497719039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040610723111857505381515083355639218606497719039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH4)) = q11EdgeS000G021082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P01AtanDown ^ 2) 3 2 q11EdgeS000G021082P01AtanH4 q11EdgeS000G021082P01AtanH3 q11EdgeS000G021082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a3c401be05574bce : q11EdgeS000G021082P01AtanH2 = N3.frac (19126918241688429310032523507019684933013537993355693248983058704168601637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanH2_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 2 4 = q11EdgeS000G021082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH2 = N3.frac (19126918241688429310032523507019684933013537993355693248983058704168601637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a3c401be05574bce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P01AtanH3 = N3.frac (9040610723111857505381515083355639218606497719039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f9d1f1d709f554ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-104475942160419390625 : Int) * (9040610723111857505381515083355639218606497719039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-944526323002701747323948642445924236187215500123656385491688840609375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH3) = N3.frac (-944526323002701747323948642445924236187215500123656385491688840609375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-944526323002701747323948642445924236187215500123656385491688840609375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126918241688429310032523507019684933013537993355693248983058704168601637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH3)) = N3.frac (19126918241688429310032523507019684933013537993355693248983058704168601637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126918241688429310032523507019684933013537993355693248983058704168601637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126918241688429310032523507019684933013537993355693248983058704168601637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH3)) = q11EdgeS000G021082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P01AtanDown ^ 2) 2 3 q11EdgeS000G021082P01AtanH3 q11EdgeS000G021082P01AtanH2 q11EdgeS000G021082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de2e5ff54f73e0d4 : q11EdgeS000G021082P01AtanH1 = N3.frac (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanH1_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 1 5 = q11EdgeS000G021082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH1 = N3.frac (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de2e5ff54f73e0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P01AtanH2 = N3.frac (19126918241688429310032523507019684933013537993355693248983058704168601637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a3c401be05574bce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-104475942160419390625 : Int) * (19126918241688429310032523507019684933013537993355693248983058704168601637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-399660560785142178306382449012366363169376409488430300603990242007120532223929255173183490625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH2) = N3.frac (-399660560785142178306382449012366363169376409488430300603990242007120532223929255173183490625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-399660560785142178306382449012366363169376409488430300603990242007120532223929255173183490625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH2)) = N3.frac (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH2)) = q11EdgeS000G021082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P01AtanDown ^ 2) 1 4 q11EdgeS000G021082P01AtanH2 q11EdgeS000G021082P01AtanH1 q11EdgeS000G021082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7856f1c889eb1bac : q11EdgeS000G021082P01AtanH0 = N3.frac (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanH0_exact : hsum (-q11EdgeS000G021082P01AtanDown ^ 2) 0 6 = q11EdgeS000G021082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge8 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (-104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P01AtanH0 = N3.frac (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7856f1c889eb1bac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P01AtanH1 = N3.frac (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de2e5ff54f73e0d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-104475942160419390625 : Int) * (1926994891383473564982826485227419424547864782435772467581296835566323960152650942054609012143551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-201324606815603430146903903357025091959029285860859017591465270927955005222909187427367738088119493150743676443609375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH1) = N3.frac (-201324606815603430146903903357025091959029285860859017591465270927955005222909187427367738088119493150743676443609375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-201324606815603430146903903357025091959029285860859017591465270927955005222909187427367738088119493150743676443609375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH1)) = N3.frac (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P01AtanDown ^ 2)) * q11EdgeS000G021082P01AtanH1)) = q11EdgeS000G021082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P01AtanDown ^ 2) 0 5 q11EdgeS000G021082P01AtanH1 q11EdgeS000G021082P01AtanH0 q11EdgeS000G021082P01AtanH1_exact hBridge33
theorem q11EdgeS000G021082P01AtanP0_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_799687a558144c5d : q11EdgeS000G021082P01AtanP1 = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanP1_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP1 = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_799687a558144c5d
  have hBridge2 : q11EdgeS000G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge10 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104475942160419390625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01AtanP0 * (q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104475942160419390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (104475942160419390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P01AtanP0 * (q11EdgeS000G021082P01AtanDown ^ 2)) = q11EdgeS000G021082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01AtanDown ^ 2) 0 q11EdgeS000G021082P01AtanP0 q11EdgeS000G021082P01AtanP1 q11EdgeS000G021082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e031d90fce0eb7c : q11EdgeS000G021082P01AtanP2 = N3.frac (10915222490307297926960068388496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanP2_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP2 = N3.frac (10915222490307297926960068388496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e031d90fce0eb7c
  have hBridge2 : q11EdgeS000G021082P01AtanP1 = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_799687a558144c5d
  have hBridge3 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge10 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104475942160419390625 : Int) * (104475942160419390625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10915222490307297926960068388496337890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01AtanP1 * (q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (10915222490307297926960068388496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10915222490307297926960068388496337890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10915222490307297926960068388496337890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P01AtanP1 * (q11EdgeS000G021082P01AtanDown ^ 2)) = q11EdgeS000G021082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01AtanDown ^ 2) 1 q11EdgeS000G021082P01AtanP1 q11EdgeS000G021082P01AtanP2 q11EdgeS000G021082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a8e9be1b64a150c2 : q11EdgeS000G021082P01AtanP3 = N3.frac (1140378153565454160825192043705836794264248128208160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanP3_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP3 = N3.frac (1140378153565454160825192043705836794264248128208160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8e9be1b64a150c2
  have hBridge2 : q11EdgeS000G021082P01AtanP2 = N3.frac (10915222490307297926960068388496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e031d90fce0eb7c
  have hBridge3 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge10 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10915222490307297926960068388496337890625 : Int) * (104475942160419390625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1140378153565454160825192043705836794264248128208160400390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01AtanP2 * (q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (1140378153565454160825192043705836794264248128208160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140378153565454160825192043705836794264248128208160400390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1140378153565454160825192043705836794264248128208160400390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P01AtanP2 * (q11EdgeS000G021082P01AtanDown ^ 2)) = q11EdgeS000G021082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01AtanDown ^ 2) 2 q11EdgeS000G021082P01AtanP2 q11EdgeS000G021082P01AtanP3 q11EdgeS000G021082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c1ea96df33c2151 : q11EdgeS000G021082P01AtanP4 = N3.frac (119142082012910250587064263628020524778906225407858509868857679426670074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanP4_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP4 = N3.frac (119142082012910250587064263628020524778906225407858509868857679426670074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9c1ea96df33c2151
  have hBridge2 : q11EdgeS000G021082P01AtanP3 = N3.frac (1140378153565454160825192043705836794264248128208160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8e9be1b64a150c2
  have hBridge3 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge10 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140378153565454160825192043705836794264248128208160400390625 : Int) * (104475942160419390625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (119142082012910250587064263628020524778906225407858509868857679426670074462890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01AtanP3 * (q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (119142082012910250587064263628020524778906225407858509868857679426670074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119142082012910250587064263628020524778906225407858509868857679426670074462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (119142082012910250587064263628020524778906225407858509868857679426670074462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P01AtanP3 * (q11EdgeS000G021082P01AtanDown ^ 2)) = q11EdgeS000G021082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01AtanDown ^ 2) 3 q11EdgeS000G021082P01AtanP3 q11EdgeS000G021082P01AtanP4 q11EdgeS000G021082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69f504ec8f1f7ac5 : q11EdgeS000G021082P01AtanP5 = N3.frac (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanP5_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP5 = N3.frac (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69f504ec8f1f7ac5
  have hBridge2 : q11EdgeS000G021082P01AtanP4 = N3.frac (119142082012910250587064263628020524778906225407858509868857679426670074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9c1ea96df33c2151
  have hBridge3 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge10 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119142082012910250587064263628020524778906225407858509868857679426670074462890625 : Int) * (104475942160419390625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01AtanP4 * (q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P01AtanP4 * (q11EdgeS000G021082P01AtanDown ^ 2)) = q11EdgeS000G021082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01AtanDown ^ 2) 4 q11EdgeS000G021082P01AtanP4 q11EdgeS000G021082P01AtanP5 q11EdgeS000G021082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ebf877936829b5ba : q11EdgeS000G021082P01AtanP6 = N3.frac (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanP6_exact : (q11EdgeS000G021082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P01AtanP6 = N3.frac (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebf877936829b5ba
  have hBridge2 : q11EdgeS000G021082P01AtanP5 = N3.frac (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69f504ec8f1f7ac5
  have hBridge3 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10221347375 : Int) * (10221347375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104475942160419390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P01AtanDown ^ 2) = (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanDown) := pow_two q11EdgeS000G021082P01AtanDown
  have hBridge10 : (q11EdgeS000G021082P01AtanDown ^ 2) = N3.frac (104475942160419390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12447481269252754785844427739066679600531973889175201555212756761418073551198654808104038238525390625 : Int) * (104475942160419390625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P01AtanP5 * (q11EdgeS000G021082P01AtanDown ^ 2)) = N3.frac (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P01AtanP5 * (q11EdgeS000G021082P01AtanDown ^ 2)) = q11EdgeS000G021082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P01AtanDown ^ 2) 5 q11EdgeS000G021082P01AtanP5 q11EdgeS000G021082P01AtanP6 q11EdgeS000G021082P01AtanP5_exact hBridge19
def q11EdgeS000G021082P01AtanSeries : QI := ⟨((70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Rat) / (9009 * 2 ^ 507)), ((70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G021082P01AtanShifted : QI := ⟨((70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Rat) / (9009 * 2 ^ 507)), ((70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G021082P01AtanPositive : QI := ⟨((558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G021082P01AtanValue : QI := ⟨((1706668486495 : Rat) / 1099511627776), ((1706668486497 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cb20157fd0914920 : q11EdgeS000G021082P01AtanSeries.lo = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef1b519693a82660 : q11EdgeS000G021082P01AtanSeries.hi = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanSeries_exact : atser q11EdgeS000G021082P01AtanRatio = q11EdgeS000G021082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P01AtanRatio q11EdgeS000G021082P01AtanDown q11EdgeS000G021082P01AtanUp q11EdgeS000G021082P01AtanH0 q11EdgeS000G021082P01AtanP6 q11EdgeS000G021082P01AtanSeries
    q11EdgeS000G021082P01AtanDown_exact q11EdgeS000G021082P01AtanUp_exact q11EdgeS000G021082P01AtanH0_exact q11EdgeS000G021082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01AtanDown = N3.frac (10221347375) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082P01AtanUp = N3.frac (20442694751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P01AtanH0 = N3.frac (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7856f1c889eb1bac
  have hBridge7 : q11EdgeS000G021082P01AtanP6 = N3.frac (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebf877936829b5ba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10221347375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10221347375 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (10221347375 : Int) * (1747356454215672338592853082618212534390937566837822631599251243794178297004221375850018169198567659007904820949644293857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (17860337306486670141936170049780324815588906922586665406212598752721109376366068523963471607440085395160343045863491710198975575375 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanH0) = N3.frac (17860337306486670141936170049780324815588906922586665406212598752721109376366068523963471607440085395160343045863491710198975575375) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10221347375 : Int) * (1300462333129354552375733325337637026030684920950440462650614890414805221979800560154216571609737002290785312652587890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) = N3.frac (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) / (13 : Rat)) = N3.frac (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((17860337306486670141936170049780324815588906922586665406212598752721109376366068523963471607440085395160343045863491710198975575375 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanH0) - ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) / (13 : Rat))) = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((17860337306486670141936170049780324815588906922586665406212598752721109376366068523963471607440085395160343045863491710198975575375 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13292477255018103689370001838639877204721547986208867128007648052277282016819526758555831149404684832805287442170083522796630859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (70173424479723942300903503736544285506974018452333497415315923467570617523455457357837496882334044894062973855381879060440692886957590496348792055225098875 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanH0) + ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) / (13 : Rat))) = N3.frac (70173424479723942300903503736544285506974018452333497415315923467570617523455457357837496882334044894062973855381879060440692886957590496348792055225098875) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20442694751 : Int) * 549755813888 - (10221347375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G021082P01AtanUp - q11EdgeS000G021082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((70173424479723942300903503736544285506974018452333497415315923467570617523455457357837496882334044894062973855381879060440692886957590496348792055225098875 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanH0) + ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P01AtanUp - q11EdgeS000G021082P01AtanDown)) = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P01AtanSeries.lo = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb20157fd0914920
  have hBridge52 : q11EdgeS000G021082P01AtanSeries.hi = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef1b519693a82660
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanH0) - ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) / (13 : Rat))) = q11EdgeS000G021082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanH0) + ((q11EdgeS000G021082P01AtanDown * q11EdgeS000G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P01AtanUp - q11EdgeS000G021082P01AtanDown)) = q11EdgeS000G021082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3571e4afc705cf98 : q11EdgeS000G021082P01AtanShifted.lo = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_610d62813bc7f8ee : q11EdgeS000G021082P01AtanShifted.hi = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanShifted_exact : atanS q11EdgeS000G021082P01AtanReduced = q11EdgeS000G021082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P01AtanReduced q11EdgeS000G021082P01AtanRatio q11EdgeS000G021082P01AtanIndex q11EdgeS000G021082P01AtanSeries q11EdgeS000G021082P01AtanShifted
    q11EdgeS000G021082P01AtanIndex_exact q11EdgeS000G021082P01AtanRatio_exact q11EdgeS000G021082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01AtanSeries.lo = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb20157fd0914920
  have hBridge5 : q11EdgeS000G021082P01AtanSeries.hi = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef1b519693a82660
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P01AtanSeries.lo) = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P01AtanSeries.hi) = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P01AtanShifted.lo = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3571e4afc705cf98
  have hBridge17 : q11EdgeS000G021082P01AtanShifted.hi = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_610d62813bc7f8ee
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P01AtanSeries.lo) = q11EdgeS000G021082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P01AtanSeries.hi) = q11EdgeS000G021082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c7b1a0ef63bbb7b5 : q11EdgeS000G021082P01AtanPositive.lo = N3.frac (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a989daeb556674e : q11EdgeS000G021082P01AtanPositive.hi = N3.frac (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P01AtanPositive_exact : atanP q11EdgeS000G021082P01AtanMagnitude = q11EdgeS000G021082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P01AtanMagnitude q11EdgeS000G021082P01AtanReduced q11EdgeS000G021082P01AtanShifted q11EdgeS000G021082P01AtanPositive
    q11EdgeS000G021082P01AtanReduced_exact q11EdgeS000G021082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01AtanMagnitude = N3.frac (317383930717450205783) (5900967893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt7 : (1 : Int) * 5900967893750000000 < (317383930717450205783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311482962823700205782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P01AtanShifted.lo = N3.frac (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3571e4afc705cf98
  have hBridge24 : q11EdgeS000G021082P01AtanShifted.hi = N3.frac (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_610d62813bc7f8ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (70173424483157027346044711501744091347209203419190079528019625261771074682789560628714848990691446954914902464778715098340198778762411152219728110196335227 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P01AtanShifted.hi) = N3.frac (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (70173424479723942300885080363068830415260551629785142545510179402061732033616038757637040569458733029975615473408804167262424758562742760586195924854005125 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P01AtanShifted.lo) = N3.frac (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P01AtanPositive.lo = N3.frac (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7b1a0ef63bbb7b5
  have hBridge46 : q11EdgeS000G021082P01AtanPositive.hi = N3.frac (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a989daeb556674e
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P01AtanShifted.hi) = q11EdgeS000G021082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P01AtanShifted.lo) = q11EdgeS000G021082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P01AtanValue_exact : atanI q11EdgeS000G021082P01AtanArgument = q11EdgeS000G021082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P01AtanArgument q11EdgeS000G021082P01AtanMagnitude q11EdgeS000G021082P01AtanPositive q11EdgeS000G021082P01AtanValue
    q11EdgeS000G021082P01AtanMagnitude_exact q11EdgeS000G021082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01AtanArgument = N3.frac (317383930717450205783) (5900967893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt7 : (0 : Int) * 5900967893750000000 ≤ (317383930717450205783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317383930717450205783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P01AtanPositive.lo = N3.frac (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7b1a0ef63bbb7b5
  have hBridge10 : q11EdgeS000G021082P01AtanPositive.hi = N3.frac (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a989daeb556674e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706668486495 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 311047124380946803956437367676035654553893947241132102369707341089554185119455814208698442012286710925177420073925364024903705591836509687148627490991185742201263275114496 rfl
  have hInt13 : (558770948219559687302306676600627700197861251539934455803990616833345309904908567661198451387451144697730480670039336878841255224125767256927379371292981192944730706351221 : Int) * 1099511627776 < ((1706668486495 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48937934048451903403777793197009276626766797299907578885846515541037482016893222228598680323700478427512254453725864975609456813215754790603285412484014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P01AtanPositive.lo) = N3.frac (1706668486495) 1099511627776 := root129_rdn_cert (1706668486495 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706668486497 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 311047126361917422526710461013591890811517010657445855100925082092451086653517055336996211286321774885766728738149731143306525131142333363610939302430527210190240871350271 rfl
  have hInt17 : (558770948219887091807467315006433146811210775123898387371220276095344688480213047633045200962035240679948560271222171130646758156490706865182349604680387948950128454462347 : Int) * 1099511627776 ≤ (1706668486497 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48937932067481284833504699859453040369143733883593826154628774538140580482831981100300911049665414466922945789501497857206637273909931114140973601044672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G021082P01AtanPositive.hi) = N3.frac (1706668486497) 1099511627776 := root129_rup_cert (1706668486497 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P01AtanValue.lo = N3.frac (1706668486495) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082P01AtanValue.hi = N3.frac (1706668486497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706668486495 : Int) * 1099511627776 = (1706668486495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P01AtanPositive.lo) = q11EdgeS000G021082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706668486497 : Int) * 1099511627776 = (1706668486497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P01AtanPositive.hi) = q11EdgeS000G021082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P01 : EV := ⟨⟨((-586295070077 : Rat) / 1099511627776), ((-293147535037 : Rat) / 549755813888)⟩, ⟨((1558130592607 : Rat) / 2199023255552), ((1558130592609 : Rat) / 2199023255552)⟩, ⟨((1706668486495 : Rat) / 1099511627776), ((1706668486497 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082P01AtU_exact : edge q11EdgeS000G021082P01U q11EdgeS000G021082Y = q11EdgeS000G021082P01 := by
  refine q11Edge082_exact q11EdgeS000G021082P01U q11EdgeS000G021082Y q11EdgeS000G021082P01LogArgument q11EdgeS000G021082P01AtanArgument q11EdgeS000G021082P01LogValue q11EdgeS000G021082P01AtanValue q11EdgeS000G021082P01
    q11EdgeS000G021082P01LogArgument_exact q11EdgeS000G021082P01AtanArgument_exact q11EdgeS000G021082P01LogValue_exact q11EdgeS000G021082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P01U = N3.frac (317383930717450205783) (156292496729912022500) := rfl
  have hBridge5 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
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
  have hInt17 : 0 < (156292496729912022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156292496729912022499 rfl
  have hInt18 : (0 : Int) * 156292496729912022500 ≤ (317383930717450205783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317383930717450205783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P01LogValue.lo = N3.frac (1558130592607) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P01LogValue.hi = N3.frac (1558130592609) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558130592607 : Int) * (2199023255552 : Int) = (1558130592607 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) = N3.frac (1558130592607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558130592609 : Int) * (2199023255552 : Int) = (1558130592609 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) = N3.frac (1558130592609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P01AtanValue.lo = N3.frac (1706668486495) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082P01AtanValue.hi = N3.frac (1706668486497) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558130592607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640892662945 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640892662945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68738166995472289955298934784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317383930717450205783 : Int) * (-640892662945 : Int) * (68738166995472289955298934784000 : Int) = (-40681806506691609352941021762187 : Int) * 156292496729912022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) - (1 : Rat))) = N3.frac (-40681806506691609352941021762187) (68738166995472289955298934784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1706668486495 : Int) * (2148067718608509061103091712 : Int) = (125887449301023755873828125 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.lo) = N3.frac (125887449301023755873828125) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68738166995472289955298934784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68738166995472289955298934784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-40681806506691609352941021762187 : Int) * 2148067718608509061103091712 + (125887449301023755873828125 : Int) * 68738166995472289955298934784000) * (68738166995472289955298934784000 : Int) = (-36653408129058849164978521762187 : Int) * 68738166995472289955298934784000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.lo)) = N3.frac (-36653408129058849164978521762187) (68738166995472289955298934784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558130592609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640892662943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640892662943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317383930717450205783 : Int) * (-640892662943 : Int) * (343690834977361449776494673920000 : Int) = (-203409032532823278903270208399369 : Int) * 156292496729912022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) - (1 : Rat))) = N3.frac (-203409032532823278903270208399369) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1706668486497 : Int) * (2148067718608509061103091712 : Int) = (125887449301171280071171875 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.hi) = N3.frac (125887449301171280071171875) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203409032532823278903270208399369 : Int) * 2148067718608509061103091712 + (125887449301171280071171875 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (-183267040644635874091882708399369 : Int) * 343690834977361449776494673920000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.hi)) = N3.frac (-183267040644635874091882708399369) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68738166995472289955298934784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-586295070077 : Int) * 68738166995472289955298934784000 ≤ (-36653408129058849164978521762187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55388848770859331848264522661888 rfl
  have hInt80 : (-36653408129058849164978521762187 : Int) * 1099511627776 < ((-586295070077 : Int)+1) * 68738166995472289955298934784000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13349318224612958107034412122111 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.lo))) = N3.frac (-586295070077) 1099511627776 := root129_rdn_cert (-586295070077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-586295070074 : Int)-1) * 343690834977361449776494673920000 < (-183267040644635874091882708399369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313449949742995433132918262726655 rfl
  have hInt84 : (-183267040644635874091882708399369 : Int) * 1099511627776 ≤ (-586295070074 : Int) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30240885234366016643576411193344 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.hi))) = N3.frac (-586295070074) 1099511627776 := root129_rup_cert (-586295070074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P01.g.lo = N3.frac (-586295070077) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-586295070077 : Int) * 1099511627776 = (-586295070077 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.lo))) = q11EdgeS000G021082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P01.g.hi = N3.frac (-293147535037) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-586295070074 : Int) * 549755813888 = (-293147535037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P01AtanValue.hi))) = q11EdgeS000G021082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P01.l.lo = N3.frac (1558130592607) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558130592607 : Int) * 2199023255552 = (1558130592607 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.lo) = q11EdgeS000G021082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P01.l.hi = N3.frac (1558130592609) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558130592609 : Int) * 2199023255552 = (1558130592609 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P01LogValue.hi) = q11EdgeS000G021082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P01.a.lo = N3.frac (1706668486495) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706668486495 : Int) * 1099511627776 = (1706668486495 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082P01AtanValue.lo = q11EdgeS000G021082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P01.a.hi = N3.frac (1706668486497) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706668486497 : Int) * 1099511627776 = (1706668486497 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082P01AtanValue.hi = q11EdgeS000G021082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P01_exact : edge (q11EdgeS000G021082X - pinnedEdge 1) q11EdgeS000G021082Y = q11EdgeS000G021082P01 := by
  rw [q11EdgeS000G021082P01U_exact]
  exact q11EdgeS000G021082P01AtU_exact

end Li2Lean.P0.Q11Data
end
