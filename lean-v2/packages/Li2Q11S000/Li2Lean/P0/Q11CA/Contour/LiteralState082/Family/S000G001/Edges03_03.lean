/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082P03U : Rat := ((556687179353530731519 : Rat) / 312500413630636311250)
def q11EdgeS000G001082P03LogArgument : Rat := ((309901293506721304808885030430359260047361 : Rat) / 97656508519318784834545249567006876562500)
def q11EdgeS000G001082P03AtanArgument : Rat := ((556687179353530731519 : Rat) / 823316543750000000)
theorem q11EdgeS000G001082P03U_exact : q11EdgeS000G001082X - pinnedEdge 3 = q11EdgeS000G001082P03U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (20 : Int) * 1250001654522545245000) * (312500413630636311250 : Int) = (556687179353530731519 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 3) = N3.frac (556687179353530731519) (312500413630636311250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P03U = N3.frac (556687179353530731519) (312500413630636311250) := rfl
  have hInt9 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556687179353530731519 : Int) * 312500413630636311250 = (556687179353530731519 : Int) * 312500413630636311250 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 3) = q11EdgeS000G001082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P03LogArgument_exact : q11EdgeS000G001082P03U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P03LogArgument := by
  have hBridge1 : q11EdgeS000G001082P03U = N3.frac (556687179353530731519) (312500413630636311250) := rfl
  have hInt2 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556687179353530731519 : Int) * (556687179353530731519 : Int) * (97656508519318784834545249567006876562500 : Int) = (309900615656590092363220967930359260047361 : Int) * 312500413630636311250 * 312500413630636311250 := rfl
  have hBridge6 : (q11EdgeS000G001082P03U * q11EdgeS000G001082P03U) = N3.frac (309900615656590092363220967930359260047361) (97656508519318784834545249567006876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03U ^ 2) = (q11EdgeS000G001082P03U * q11EdgeS000G001082P03U) := pow_two q11EdgeS000G001082P03U
  have hBridge8 : (q11EdgeS000G001082P03U ^ 2) = N3.frac (309900615656590092363220967930359260047361) (97656508519318784834545249567006876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309900615656590092363220967930359260047361 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 97656508519318784834545249567006876562500) * (97656508519318784834545249567006876562500 : Int) = (309901293506721304808885030430359260047361 : Int) * 97656508519318784834545249567006876562500 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P03U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (309901293506721304808885030430359260047361) (97656508519318784834545249567006876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P03LogArgument = N3.frac (309901293506721304808885030430359260047361) (97656508519318784834545249567006876562500) := rfl
  have hInt23 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309901293506721304808885030430359260047361 : Int) * 97656508519318784834545249567006876562500 = (309901293506721304808885030430359260047361 : Int) * 97656508519318784834545249567006876562500 := rfl
  have hBridge26 : ((q11EdgeS000G001082P03U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P03AtanArgument_exact : q11EdgeS000G001082P03U / q11EdgeS000G001082Y = q11EdgeS000G001082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P03U = N3.frac (556687179353530731519) (312500413630636311250) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (823316543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556687179353530731519 : Int) * 250000330904509049 * (823316543750000000 : Int) = (556687179353530731519 : Int) * 312500413630636311250 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P03U / q11EdgeS000G001082Y) = N3.frac (556687179353530731519) (823316543750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P03AtanArgument = N3.frac (556687179353530731519) (823316543750000000) := rfl
  have hInt10 : (823316543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (823316543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556687179353530731519 : Int) * 823316543750000000 = (556687179353530731519 : Int) * 823316543750000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P03U / q11EdgeS000G001082Y) = q11EdgeS000G001082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P03LogK : Int := 2
def q11EdgeS000G001082P03LogDown : Rat := ((436146142279 : Rat) / 549755813888)
def q11EdgeS000G001082P03LogUp : Rat := ((872292284559 : Rat) / 1099511627776)
def q11EdgeS000G001082P03LogY : Rat := ((-113609671609 : Rat) / 985901956167)
theorem q11EdgeS000G001082P03LogK_exact : logRed q11EdgeS000G001082P03LogArgument = q11EdgeS000G001082P03LogK := by
  have hBridge1 : q11EdgeS000G001082P03LogArgument = N3.frac (309901293506721304808885030430359260047361) (97656508519318784834545249567006876562500) := rfl
  have hInt2 : (97656508519318784834545249567006876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38948499805562393173377216527735448211259 : Int) * 309901293506721304808885030430359260047361 + (123598423217253333754032115261365187518687 : Int) * 97656508519318784834545249567006876562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P03LogArgument.num = (309901293506721304808885030430359260047361 : Int) ∧ q11EdgeS000G001082P03LogArgument.den = (97656508519318784834545249567006876562500 : Nat) := N3.canonical hInt2 (-38948499805562393173377216527735448211259) (123598423217253333754032115261365187518687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309901293506721304808885030430359260047361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309901293506721304808885030430359260047361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309901293506721304808885030430359260047361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97656508519318784834545249567006876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97656508519318784834545249567006876562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97656508519318784834545249567006876562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195313017038637569669090499134013753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309901293506721304808885030430359260047361 : Int) * 1 * (195313017038637569669090499134013753125000 : Int) = (309901293506721304808885030430359260047361 : Int) * 97656508519318784834545249567006876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P03LogArgument / pow2z (1 : Int)) = N3.frac (309901293506721304808885030430359260047361) (195313017038637569669090499134013753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195313017038637569669090499134013753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195313017038637569669090499134013753124999 rfl
  have hInt41 : (4 : Int) * 195313017038637569669090499134013753125000 < (309901293506721304808885030430359260047361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148451812365613635750293094755022767642082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309901293506721304808885030430359260047361 : Int) - (Nat.log2 97656508519318784834545249567006876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G001082P03LogDown_exact : rdn (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK) = q11EdgeS000G001082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogArgument = N3.frac (309901293506721304808885030430359260047361) (97656508519318784834545249567006876562500) := rfl
  have hInt10 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309901293506721304808885030430359260047361 : Int) * 1 * (390626034077275139338180998268027506250000 : Int) = (309901293506721304808885030430359260047361 : Int) * 97656508519318784834545249567006876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK) = N3.frac (309901293506721304808885030430359260047361) (390626034077275139338180998268027506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390626034077275139338180998268027506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872292284558 : Int) * 390626034077275139338180998268027506250000 ≤ (309901293506721304808885030430359260047361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365590242356157260800849187952652475599136 rfl
  have hInt18 : (309901293506721304808885030430359260047361 : Int) * 1099511627776 < ((872292284558 : Int)+1) * 390626034077275139338180998268027506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25035791721117878537331810315375030650863 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK)) = N3.frac (872292284558) 1099511627776 := root129_rdn_cert (872292284558 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P03LogDown = N3.frac (436146142279) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872292284558 : Int) * 549755813888 = (436146142279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK)) = q11EdgeS000G001082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P03LogUp_exact : rup (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK) = q11EdgeS000G001082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogArgument = N3.frac (309901293506721304808885030430359260047361) (97656508519318784834545249567006876562500) := rfl
  have hInt10 : (97656508519318784834545249567006876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309901293506721304808885030430359260047361 : Int) * 1 * (390626034077275139338180998268027506250000 : Int) = (309901293506721304808885030430359260047361 : Int) * 97656508519318784834545249567006876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK) = N3.frac (309901293506721304808885030430359260047361) (390626034077275139338180998268027506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390626034077275139338180998268027506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872292284559 : Int)-1) * 390626034077275139338180998268027506250000 < (309901293506721304808885030430359260047361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365590242356157260800849187952652475599135 rfl
  have hInt18 : (309901293506721304808885030430359260047361 : Int) * 1099511627776 ≤ (872292284559 : Int) * 390626034077275139338180998268027506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25035791721117878537331810315375030650864 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK)) = N3.frac (872292284559) 1099511627776 := root129_rup_cert (872292284559 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P03LogUp = N3.frac (872292284559) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872292284559 : Int) * 1099511627776 = (872292284559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P03LogArgument / pow2z q11EdgeS000G001082P03LogK)) = q11EdgeS000G001082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P03LogY_exact : logCoordinate q11EdgeS000G001082P03LogDown = q11EdgeS000G001082P03LogY := by
  have hBridge1 : q11EdgeS000G001082P03LogDown = N3.frac (436146142279) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436146142279 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113609671609 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P03LogDown - (1 : Rat)) = N3.frac (-113609671609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436146142279 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985901956167 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P03LogDown + (1 : Rat)) = N3.frac (985901956167) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113609671609 : Int) * 549755813888 * (985901956167 : Int) = (-113609671609 : Int) * 549755813888 * (985901956167 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P03LogDown - (1 : Rat)) / (q11EdgeS000G001082P03LogDown + (1 : Rat))) = N3.frac (-113609671609) (985901956167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P03LogDown = ((q11EdgeS000G001082P03LogDown - (1 : Rat)) / (q11EdgeS000G001082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P03LogDown = N3.frac (-113609671609) (985901956167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt23 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113609671609 : Int) * 985901956167 = (-113609671609 : Int) * 985901956167 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P03LogDown = q11EdgeS000G001082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P03LogH0 : Rat := ((15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868 : Rat) / 15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565)
def q11EdgeS000G001082P03LogH1 : Rat := ((5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863 : Rat) / 16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085)
def q11EdgeS000G001082P03LogH2 : Rat := ((3399509425508050426124975050606681094680419298781039233597642203323234528 : Rat) / 16836189475058624768192863623338828252475470352059823365028792019231386765)
def q11EdgeS000G001082P03LogH3 : Rat := ((3500394471361758301491675681728425687349036748445 : Rat) / 24249589081492360040987000726719773208081602580239)
def q11EdgeS000G001082P03LogH4 : Rat := ((400303472454112313647804 : Rat) / 3564009779637696360883593)
def q11EdgeS000G001082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P03LogP1 : Rat := ((12907157483104820648881 : Rat) / 972002667173917189331889)
def q11EdgeS000G001082P03LogP2 : Rat := ((166594714293668768534165616821477833886552161 : Rat) / 944789184993208832765727301041030124990192308321)
def q11EdgeS000G001082P03LogP3 : Rat := ((2150264213241236471361557848226483733940589613206317490655872781841 : Rat) / 918337607730470441901428924909390631953207473748717638092479564685348369)
def q11EdgeS000G001082P03LogP4 : Rat := ((27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921 : Rat) / 892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041)
def q11EdgeS000G001082P03LogP5 : Rat := ((358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401 : Rat) / 867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449)
def q11EdgeS000G001082P03LogP6 : Rat := ((4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281 : Rat) / 843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161)
theorem q11EdgeS000G001082P03LogH6_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 6 0 = q11EdgeS000G001082P03LogH6 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P03LogH5_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 5 1 = q11EdgeS000G001082P03LogH5 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907157483104820648881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 972002667173917189331889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH6)) = q11EdgeS000G001082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 5 0 q11EdgeS000G001082P03LogH6 q11EdgeS000G001082P03LogH5 q11EdgeS000G001082P03LogH6_exact hBridge32
theorem q11EdgeS000G001082P03LogH4_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 4 2 = q11EdgeS000G001082P03LogH4 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH4 = N3.frac (400303472454112313647804) (3564009779637696360883593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10692029338913089082650779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907157483104820648881 : Int) * (1 : Int) * (10692029338913089082650779 : Int) = (12907157483104820648881 : Int) * 972002667173917189331889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH5) = N3.frac (12907157483104820648881) (10692029338913089082650779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10692029338913089082650779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3564009779637696360883593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10692029338913089082650779 + (12907157483104820648881 : Int) * 9) * (3564009779637696360883593 : Int) = (400303472454112313647804 : Int) * 9 * 10692029338913089082650779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH5)) = N3.frac (400303472454112313647804) (3564009779637696360883593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3564009779637696360883593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3564009779637696360883593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (400303472454112313647804 : Int) * 3564009779637696360883593 = (400303472454112313647804 : Int) * 3564009779637696360883593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH5)) = q11EdgeS000G001082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 4 1 q11EdgeS000G001082P03LogH5 q11EdgeS000G001082P03LogH4 q11EdgeS000G001082P03LogH5_exact hBridge32
theorem q11EdgeS000G001082P03LogH3_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 3 3 = q11EdgeS000G001082P03LogH3 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH3 = N3.frac (3500394471361758301491675681728425687349036748445) (24249589081492360040987000726719773208081602580239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P03LogH4 = N3.frac (400303472454112313647804) (3564009779637696360883593) := rfl
  have hInt19 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3564009779637696360883593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3464227011641765720141000103817110458297371797177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907157483104820648881 : Int) * (400303472454112313647804 : Int) * (3464227011641765720141000103817110458297371797177 : Int) = (5166779959998940192953653987330747007380707324 : Int) * 972002667173917189331889 * 3564009779637696360883593 := rfl
  have hBridge23 : ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH4) = N3.frac (5166779959998940192953653987330747007380707324) (3464227011641765720141000103817110458297371797177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3464227011641765720141000103817110458297371797177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24249589081492360040987000726719773208081602580239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3464227011641765720141000103817110458297371797177 + (5166779959998940192953653987330747007380707324 : Int) * 7) * (24249589081492360040987000726719773208081602580239 : Int) = (3500394471361758301491675681728425687349036748445 : Int) * 7 * 3464227011641765720141000103817110458297371797177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH4)) = N3.frac (3500394471361758301491675681728425687349036748445) (24249589081492360040987000726719773208081602580239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24249589081492360040987000726719773208081602580239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24249589081492360040987000726719773208081602580239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3500394471361758301491675681728425687349036748445 : Int) * 24249589081492360040987000726719773208081602580239 = (3500394471361758301491675681728425687349036748445 : Int) * 24249589081492360040987000726719773208081602580239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH4)) = q11EdgeS000G001082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 3 2 q11EdgeS000G001082P03LogH4 q11EdgeS000G001082P03LogH3 q11EdgeS000G001082P03LogH4_exact hBridge32
theorem q11EdgeS000G001082P03LogH2_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 2 4 = q11EdgeS000G001082P03LogH2 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH2 = N3.frac (3399509425508050426124975050606681094680419298781039233597642203323234528) (16836189475058624768192863623338828252475470352059823365028792019231386765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P03LogH3 = N3.frac (3500394471361758301491675681728425687349036748445) (24249589081492360040987000726719773208081602580239) := rfl
  have hInt19 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24249589081492360040987000726719773208081602580239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3367237895011724953638572724667765650495094070411964673005758403846277353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907157483104820648881 : Int) * (3500394471361758301491675681728425687349036748445 : Int) * (3367237895011724953638572724667765650495094070411964673005758403846277353 : Int) = (6454306099265094497280465187783088837065045673814912118376759895391435 : Int) * 972002667173917189331889 * 24249589081492360040987000726719773208081602580239 := rfl
  have hBridge23 : ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH3) = N3.frac (6454306099265094497280465187783088837065045673814912118376759895391435) (3367237895011724953638572724667765650495094070411964673005758403846277353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3367237895011724953638572724667765650495094070411964673005758403846277353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16836189475058624768192863623338828252475470352059823365028792019231386765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3367237895011724953638572724667765650495094070411964673005758403846277353 + (6454306099265094497280465187783088837065045673814912118376759895391435 : Int) * 5) * (16836189475058624768192863623338828252475470352059823365028792019231386765 : Int) = (3399509425508050426124975050606681094680419298781039233597642203323234528 : Int) * 5 * 3367237895011724953638572724667765650495094070411964673005758403846277353 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH3)) = N3.frac (3399509425508050426124975050606681094680419298781039233597642203323234528) (16836189475058624768192863623338828252475470352059823365028792019231386765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16836189475058624768192863623338828252475470352059823365028792019231386765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16836189475058624768192863623338828252475470352059823365028792019231386765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3399509425508050426124975050606681094680419298781039233597642203323234528 : Int) * 16836189475058624768192863623338828252475470352059823365028792019231386765 = (3399509425508050426124975050606681094680419298781039233597642203323234528 : Int) * 16836189475058624768192863623338828252475470352059823365028792019231386765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH3)) = q11EdgeS000G001082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 2 3 q11EdgeS000G001082P03LogH3 q11EdgeS000G001082P03LogH2 q11EdgeS000G001082P03LogH3_exact hBridge32
theorem q11EdgeS000G001082P03LogH1_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 1 5 = q11EdgeS000G001082P03LogH1 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH1 = N3.frac (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863) (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P03LogH2 = N3.frac (3399509425508050426124975050606681094680419298781039233597642203323234528) (16836189475058624768192863623338828252475470352059823365028792019231386765) := rfl
  have hInt19 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16836189475058624768192863623338828252475470352059823365028792019231386765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907157483104820648881 : Int) * (3399509425508050426124975050606681094680419298781039233597642203323234528 : Int) * (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) = (43878003520331602918159139796382016020203533570897540270669776120585317797663185001808703763168 : Int) * 972002667173917189331889 * 16836189475058624768192863623338828252475470352059823365028792019231386765 := rfl
  have hBridge23 : ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH2) = N3.frac (43878003520331602918159139796382016020203533570897540270669776120585317797663185001808703763168) (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 + (43878003520331602918159139796382016020203533570897540270669776120585317797663185001808703763168 : Int) * 3) * (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) = (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863 : Int) * 3 * 16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH2)) = N3.frac (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863) (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863 : Int) * 16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 = (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863 : Int) * 16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH2)) = q11EdgeS000G001082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 1 4 q11EdgeS000G001082P03LogH2 q11EdgeS000G001082P03LogH1 q11EdgeS000G001082P03LogH2_exact hBridge32
theorem q11EdgeS000G001082P03LogH0_exact : hsum (q11EdgeS000G001082P03LogY ^ 2) 0 6 = q11EdgeS000G001082P03LogH0 := by
  have hBridge1 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt2 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge6 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge8 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P03LogH0 = N3.frac (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868) (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P03LogH1 = N3.frac (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863) (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085) := rfl
  have hInt19 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907157483104820648881 : Int) * (5498818361787803605783841783406460640347974084768295446712608640666696769309296430405571806112863 : Int) * (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) = (70974114566583640277288650544372817504974030894996042309390659194092346710921300682980331680184153907718418421980656303 : Int) * 972002667173917189331889 * 16364821074802416008597047930830235872983311653592193719325816593638334354534899736211289307049085 := rfl
  have hBridge23 : ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH1) = N3.frac (70974114566583640277288650544372817504974030894996042309390659194092346710921300682980331680184153907718418421980656303) (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 + (70974114566583640277288650544372817504974030894996042309390659194092346710921300682980331680184153907718418421980656303 : Int) * 1) * (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) = (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868 : Int) * 1 * 15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH1)) = N3.frac (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868) (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868 : Int) * 15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 = (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868 : Int) * 15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P03LogY ^ 2) * q11EdgeS000G001082P03LogH1)) = q11EdgeS000G001082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 0 5 q11EdgeS000G001082P03LogH1 q11EdgeS000G001082P03LogH0 q11EdgeS000G001082P03LogH1_exact hBridge32
theorem q11EdgeS000G001082P03LogP0_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P03LogP0 := by
  have hBridge1 : q11EdgeS000G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P03LogP1_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P03LogP1 := by
  have hBridge1 : q11EdgeS000G001082P03LogP1 = N3.frac (12907157483104820648881) (972002667173917189331889) := rfl
  have hBridge2 : q11EdgeS000G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt4 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge8 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge10 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12907157483104820648881 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 1 * 972002667173917189331889 := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogP0 * (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12907157483104820648881 : Int) * 972002667173917189331889 = (12907157483104820648881 : Int) * 972002667173917189331889 := rfl
  have hBridge19 : (q11EdgeS000G001082P03LogP0 * (q11EdgeS000G001082P03LogY ^ 2)) = q11EdgeS000G001082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 0 q11EdgeS000G001082P03LogP0 q11EdgeS000G001082P03LogP1 q11EdgeS000G001082P03LogP0_exact hBridge19
theorem q11EdgeS000G001082P03LogP2_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P03LogP2 := by
  have hBridge1 : q11EdgeS000G001082P03LogP2 = N3.frac (166594714293668768534165616821477833886552161) (944789184993208832765727301041030124990192308321) := rfl
  have hBridge2 : q11EdgeS000G001082P03LogP1 = N3.frac (12907157483104820648881) (972002667173917189331889) := rfl
  have hBridge3 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt4 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge8 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge10 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge9.trans hBridge8
  have hInt11 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944789184993208832765727301041030124990192308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12907157483104820648881 : Int) * (12907157483104820648881 : Int) * (944789184993208832765727301041030124990192308321 : Int) = (166594714293668768534165616821477833886552161 : Int) * 972002667173917189331889 * 972002667173917189331889 := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogP1 * (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (166594714293668768534165616821477833886552161) (944789184993208832765727301041030124990192308321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944789184993208832765727301041030124990192308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944789184993208832765727301041030124990192308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166594714293668768534165616821477833886552161 : Int) * 944789184993208832765727301041030124990192308321 = (166594714293668768534165616821477833886552161 : Int) * 944789184993208832765727301041030124990192308321 := rfl
  have hBridge19 : (q11EdgeS000G001082P03LogP1 * (q11EdgeS000G001082P03LogY ^ 2)) = q11EdgeS000G001082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 1 q11EdgeS000G001082P03LogP1 q11EdgeS000G001082P03LogP2 q11EdgeS000G001082P03LogP1_exact hBridge19
theorem q11EdgeS000G001082P03LogP3_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P03LogP3 := by
  have hBridge1 : q11EdgeS000G001082P03LogP3 = N3.frac (2150264213241236471361557848226483733940589613206317490655872781841) (918337607730470441901428924909390631953207473748717638092479564685348369) := rfl
  have hBridge2 : q11EdgeS000G001082P03LogP2 = N3.frac (166594714293668768534165616821477833886552161) (944789184993208832765727301041030124990192308321) := rfl
  have hBridge3 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt4 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge8 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge10 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge9.trans hBridge8
  have hInt11 : (944789184993208832765727301041030124990192308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918337607730470441901428924909390631953207473748717638092479564685348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166594714293668768534165616821477833886552161 : Int) * (12907157483104820648881 : Int) * (918337607730470441901428924909390631953207473748717638092479564685348369 : Int) = (2150264213241236471361557848226483733940589613206317490655872781841 : Int) * 944789184993208832765727301041030124990192308321 * 972002667173917189331889 := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogP2 * (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (2150264213241236471361557848226483733940589613206317490655872781841) (918337607730470441901428924909390631953207473748717638092479564685348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918337607730470441901428924909390631953207473748717638092479564685348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918337607730470441901428924909390631953207473748717638092479564685348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2150264213241236471361557848226483733940589613206317490655872781841 : Int) * 918337607730470441901428924909390631953207473748717638092479564685348369 = (2150264213241236471361557848226483733940589613206317490655872781841 : Int) * 918337607730470441901428924909390631953207473748717638092479564685348369 := rfl
  have hBridge19 : (q11EdgeS000G001082P03LogP2 * (q11EdgeS000G001082P03LogY ^ 2)) = q11EdgeS000G001082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 2 q11EdgeS000G001082P03LogP2 q11EdgeS000G001082P03LogP3 q11EdgeS000G001082P03LogP2_exact hBridge19
theorem q11EdgeS000G001082P03LogP4_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P03LogP4 := by
  have hBridge1 : q11EdgeS000G001082P03LogP4 = N3.frac (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921) (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041) := rfl
  have hBridge2 : q11EdgeS000G001082P03LogP3 = N3.frac (2150264213241236471361557848226483733940589613206317490655872781841) (918337607730470441901428924909390631953207473748717638092479564685348369) := rfl
  have hBridge3 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt4 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge8 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge10 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge9.trans hBridge8
  have hInt11 : (918337607730470441901428924909390631953207473748717638092479564685348369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2150264213241236471361557848226483733940589613206317490655872781841 : Int) * (12907157483104820648881 : Int) * (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 : Int) = (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921 : Int) * 918337607730470441901428924909390631953207473748717638092479564685348369 * 972002667173917189331889 := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogP3 * (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921) (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921 : Int) * 892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 = (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921 : Int) * 892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 := rfl
  have hBridge19 : (q11EdgeS000G001082P03LogP3 * (q11EdgeS000G001082P03LogY ^ 2)) = q11EdgeS000G001082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 3 q11EdgeS000G001082P03LogP3 q11EdgeS000G001082P03LogP4 q11EdgeS000G001082P03LogP3_exact hBridge19
theorem q11EdgeS000G001082P03LogP5_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P03LogP5 := by
  have hBridge1 : q11EdgeS000G001082P03LogP5 = N3.frac (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401) (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449) := rfl
  have hBridge2 : q11EdgeS000G001082P03LogP4 = N3.frac (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921) (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041) := rfl
  have hBridge3 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt4 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge8 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge10 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge9.trans hBridge8
  have hInt11 : (892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27753798830589125095604385938388719072519180443568640788752745960334137905468960173769921 : Int) * (12907157483104820648881 : Int) * (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 : Int) = (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401 : Int) * 892626604080131782287111705318012865799089726559574202872317268743909146610994531066070325839041 * 972002667173917189331889 := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogP4 * (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401) (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401 : Int) * 867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 = (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401 : Int) * 867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 := rfl
  have hBridge19 : (q11EdgeS000G001082P03LogP4 * (q11EdgeS000G001082P03LogY ^ 2)) = q11EdgeS000G001082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 4 q11EdgeS000G001082P03LogP4 q11EdgeS000G001082P03LogP5 q11EdgeS000G001082P03LogP4_exact hBridge19
theorem q11EdgeS000G001082P03LogP6_exact : (q11EdgeS000G001082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P03LogP6 := by
  have hBridge1 : q11EdgeS000G001082P03LogP6 = N3.frac (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281) (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161) := rfl
  have hBridge2 : q11EdgeS000G001082P03LogP5 = N3.frac (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401) (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449) := rfl
  have hBridge3 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hInt4 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge8 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge10 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge9.trans hBridge8
  have hInt11 : (867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358222652260824246478488331456317265234582217144026122170102217589465055725160411753930410799487752635220108401 : Int) * (12907157483104820648881 : Int) * (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 : Int) = (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281 : Int) * 867635439956284284199021338622511904506420665840108755595505322347835098424769441374755018022067352989574091548142478449 * 972002667173917189331889 := rfl
  have hBridge15 : (q11EdgeS000G001082P03LogP5 * (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281) (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281 : Int) * 843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 = (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281 : Int) * 843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 := rfl
  have hBridge19 : (q11EdgeS000G001082P03LogP5 * (q11EdgeS000G001082P03LogY ^ 2)) = q11EdgeS000G001082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03LogY ^ 2) 5 q11EdgeS000G001082P03LogP5 q11EdgeS000G001082P03LogP6 q11EdgeS000G001082P03LogP5_exact hBridge19
def q11EdgeS000G001082P03LogPositive : QI := ⟨((317428328575 : Rat) / 274877906944), ((1269713314305 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P03LogPositive_exact : logPos q11EdgeS000G001082P03LogArgument q11EdgeS000G001082P03LogK = q11EdgeS000G001082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P03LogArgument q11EdgeS000G001082P03LogK q11EdgeS000G001082P03LogDown q11EdgeS000G001082P03LogUp q11EdgeS000G001082P03LogY q11EdgeS000G001082P03LogH0 q11EdgeS000G001082P03LogP6 q11EdgeS000G001082P03LogPositive
    q11EdgeS000G001082P03LogDown_exact q11EdgeS000G001082P03LogUp_exact q11EdgeS000G001082P03LogY_exact q11EdgeS000G001082P03LogH0_exact q11EdgeS000G001082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03LogDown = N3.frac (436146142279) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082P03LogUp = N3.frac (872292284559) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P03LogY = N3.frac (-113609671609) (985901956167) := rfl
  have hBridge7 : q11EdgeS000G001082P03LogH0 = N3.frac (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868) (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565) := rfl
  have hBridge8 : q11EdgeS000G001082P03LogP6 = N3.frac (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281) (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436146142279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436146142278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985901956167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985901956166 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113609671609 : Int) * 1 < (0 : Int) * 985901956167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113609671608 rfl
  have hBridge16 : q11EdgeS000G001082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082P03LogY) = N3.frac (113609671609) (985901956167) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113609671609) (985901956167))
  have hInt18 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113609671609 : Int) * (15977623847098462183926013191957091066789352904630323228226988235571069151165027725886822328751418958716576763471259427868 : Int) * (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) = (-1815212598360983516204739317090846996116845869472661317502392892754335498844889179703381953069977346892567014202609850509728702999612 : Int) * 985901956167 * 15906649732531878543648724541412718249284378873735327185917597576376976804454106425203841997071234804808858345049278771565 := rfl
  have hBridge22 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0) = N3.frac (-1815212598360983516204739317090846996116845869472661317502392892754335498844889179703381953069977346892567014202609850509728702999612) (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1815212598360983516204739317090846996116845869472661317502392892754335498844889179703381953069977346892567014202609850509728702999612 : Int) * (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) = (-3630425196721967032409478634181693992233691738945322635004785785508670997689778359406763906139954693785134028405219701019457405999224 : Int) * 1 * 15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) = N3.frac (-3630425196721967032409478634181693992233691738945322635004785785508670997689778359406763906139954693785134028405219701019457405999224) (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831454461632764132616149554188927974387199677889926004836889676255391508112836917615978717978600611962477167329232217539750008851921869331011664802765262887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113609671609 : Int) * (4623636186745953671536509485056362703705871793837739942197287497393442410275840978755890194769732483954655387713674504139851979349281 : Int) * (831454461632764132616149554188927974387199677889926004836889676255391508112836917615978717978600611962477167329232217539750008851921869331011664802765262887 : Int) = (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * 985901956167 * 843343961772123404733568604055413819982263601425381474138033833127256578828194422358636896187178525385964802355840031974056377176164618890960161 := rfl
  have hBridge32 : ((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) = N3.frac (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129) (831454461632764132616149554188927974387199677889926004836889676255391508112836917615978717978600611962477167329232217539750008851921869331011664802765262887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985901956167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113609671609 : Int) * (-113609671609 : Int) * (972002667173917189331889 : Int) = (12907157483104820648881 : Int) * 985901956167 * 985901956167 := rfl
  have hBridge37 : (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) = N3.frac (12907157483104820648881) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082P03LogY ^ 2) = (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogY) := pow_two q11EdgeS000G001082P03LogY
  have hBridge39 : (q11EdgeS000G001082P03LogY ^ 2) = N3.frac (12907157483104820648881) (972002667173917189331889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 972002667173917189331889 - (12907157483104820648881 : Int) * 1) * (972002667173917189331889 : Int) = (959095509690812368683008 : Int) * 1 * 972002667173917189331889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2)) = N3.frac (959095509690812368683008) (972002667173917189331889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (831454461632764132616149554188927974387199677889926004836889676255391508112836917615978717978600611962477167329232217539750008851921869331011664802765262887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (972002667173917189331889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (820413634237170132769733845395347231240040811405709264879637075740298743875322058592511775254173647409861890978691544600403720832919572263251107842688548864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (959095509690812368683008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * 972002667173917189331889 * (820413634237170132769733845395347231240040811405709264879637075740298743875322058592511775254173647409861890978691544600403720832919572263251107842688548864 : Int) = (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * 831454461632764132616149554188927974387199677889926004836889676255391508112836917615978717978600611962477167329232217539750008851921869331011664802765262887 * (959095509690812368683008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))) = N3.frac (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129) (820413634237170132769733845395347231240040811405709264879637075740298743875322058592511775254173647409861890978691544600403720832919572263251107842688548864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (820413634237170132769733845395347231240040811405709264879637075740298743875322058592511775254173647409861890978691544600403720832919572263251107842688548864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * (410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 : Int) = (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * 1 * 820413634237170132769733845395347231240040811405709264879637075740298743875322058592511775254173647409861890978691544600403720832919572263251107842688548864 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2)))) = N3.frac (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129) (410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G001082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G001082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872292284559 : Int) * 549755813888 - (436146142279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G001082P03LogUp - q11EdgeS000G001082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872292284558 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436146142279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872292284558 : Int) = (1 : Int) * 1099511627776 * (436146142279 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082P03LogUp - q11EdgeS000G001082P03LogDown) / q11EdgeS000G001082P03LogDown) = N3.frac (1) (872292284558) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3630425196721967032409478634181693992233691738945322635004785785508670997689778359406763906139954693785134028405219701019457405999224 : Int) * 410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 - (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * 15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355) * (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) = (-5222886756695525036240811938393081294757839554250861048799575455606947180924043112885761813612406689460062531184796970701775563463084064419668077854339450783 : Int) * 15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 * 410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) = N3.frac (-5222886756695525036240811938393081294757839554250861048799575455606947180924043112885761813612406689460062531184796970701775563463084064419668077854339450783) (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5222886756695525036240811938393081294757839554250861048799575455606947180924043112885761813612406689460062531184796970701775563463084064419668077854339450783 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760) * (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 : Int) = (2484685907730891531733753634352469122910824109433101196178563575533333705547267812828114073855490151890804673153424873905039477195026900549846632550791660257948332845195409 : Int) * 22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogK : Rat) * L2.lo)) = N3.frac (2484685907730891531733753634352469122910824109433101196178563575533333705547267812828114073855490151890804673153424873905039477195026900549846632550791660257948332845195409) (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3630425196721967032409478634181693992233691738945322635004785785508670997689778359406763906139954693785134028405219701019457405999224 : Int) * 410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 + (525289788815696794932790693051367059624019461822961384663776474469430435701491740702761830402252356874868260244913133734044494383740463920263129 : Int) * 15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355) * (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) = (-5222886756637743159471085290950474318522189177692218907999049703293931768732405764958597722135102888115814771928561462074835118752339170037456626823110506593 : Int) * 15682397087366466393870532619073338923662288679491227370809934745419159620132888163184471296636518278907227860914086200898440235991355 * 410206817118585066384866922697673615620020405702854632439818537870149371937661029296255887627086823704930945489345772300201860416459786131625553921344274432 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) = N3.frac (-5222886756637743159471085290950474318522189177692218907999049703293931768732405764958597722135102888115814771928561462074835118752339170037456626823110506593) (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872292284558 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5222886756637743159471085290950474318522189177692218907999049703293931768732405764958597722135102888115814771928561462074835118752339170037456626823110506593 : Int) * 872292284558 + (1 : Int) * 22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760) * (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) = (-5222886756611878692547645433825831633418693030555200013755110177862944734583233524428572299606500206989118620578591765967067040583283034371155164347439691873 : Int) * 22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 * 872292284558 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogUp - q11EdgeS000G001082P03LogDown) / q11EdgeS000G001082P03LogDown)) = N3.frac (-5222886756611878692547645433825831633418693030555200013755110177862944734583233524428572299606500206989118620578591765967067040583283034371155164347439691873) (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5222886756611878692547645433825831633418693030555200013755110177862944734583233524428572299606500206989118620578591765967067040583283034371155164347439691873 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760) * (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 : Int) = (2484685907738868668702203155841640534295547952549137147102737648025105065554476601473181855772971497610478979855579486955714957740416940470799917591905545697294532923334511 : Int) * 22561374941522178651167680748372048859101122313657004784190019582858215456571356611294073819489775303771202001914017476511102322905288237239405465673935093760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogUp - q11EdgeS000G001082P03LogDown) / q11EdgeS000G001082P03LogDown)) + ((q11EdgeS000G001082P03LogK : Rat) * L2.hi)) = N3.frac (2484685907738868668702203155841640534295547952549137147102737648025105065554476601473181855772971497610478979855579486955714957740416940470799917591905545697294532923334511) (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269713314300 : Int) * 2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 ≤ (2484685907730891531733753634352469122910824109433101196178563575533333705547267812828114073855490151890804673153424873905039477195026900549846632550791660257948332845195409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18508177344862645886753843910047842565133252403740609332979521684460191223278675643505559938057842718428717164347537296676758390067833788435421345539488726249570392080384 rfl
  have hInt115 : (2484685907730891531733753634352469122910824109433101196178563575533333705547267812828114073855490151890804673153424873905039477195026900549846632550791660257948332845195409 : Int) * 1099511627776 < ((1269713314300 : Int)+1) * 2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133112205109263583510798717694647368759665552228160634276450751644150749382967949426501174861305799380112733518675674803457359013466887322805486864636511273750429607919615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogK : Rat) * L2.lo))) = N3.frac (1269713314300) 1099511627776 := root129_rdn_cert (1269713314300 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269713314305 : Int)-1) * 2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 < (2484685907738868668702203155841640534295547952549137147102737648025105065554476601473181855772971497610478979855579486955714957740416940470799917591905545697294532923334511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182981500700397055743693686592317922017078483050821628697810835513458726229914585307171563094710424974547916207865479688963335080897754553111052116360853841152003366977535 rfl
  have hInt119 : (2484685907738868668702203155841640534295547952549137147102737648025105065554476601473181855772971497610478979855579486955714957740416940470799917591905545697294532923334511 : Int) * 1099511627776 ≤ (1269713314305 : Int) * 2151620382454126229397552561604695211324798804631901243609430273328610940606246625070006734799363642098541450683023212100134117403534721111240908210176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1968638881753729173653858875012377289307720321581079614911619437815152214376332039762835171704653217123993534475157732411170782322636966558129856093815146158847996633022464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogUp - q11EdgeS000G001082P03LogDown) / q11EdgeS000G001082P03LogDown)) + ((q11EdgeS000G001082P03LogK : Rat) * L2.hi))) = N3.frac (1269713314305) 1099511627776 := root129_rup_cert (1269713314305 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082P03LogPositive.lo = N3.frac (317428328575) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G001082P03LogPositive.hi = N3.frac (1269713314305) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269713314300 : Int) * 274877906944 = (317428328575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogK : Rat) * L2.lo))) = q11EdgeS000G001082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269713314305 : Int) * 1099511627776 = (1269713314305 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082P03LogY * q11EdgeS000G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P03LogY) * q11EdgeS000G001082P03LogP6) / ((1 : Rat) - (q11EdgeS000G001082P03LogY ^ 2))))) + ((q11EdgeS000G001082P03LogUp - q11EdgeS000G001082P03LogDown) / q11EdgeS000G001082P03LogDown)) + ((q11EdgeS000G001082P03LogK : Rat) * L2.hi))) = q11EdgeS000G001082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082P03LogValue : QI := ⟨((317428328575 : Rat) / 274877906944), ((1269713314305 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P03LogValue_exact : logI q11EdgeS000G001082P03LogArgument = q11EdgeS000G001082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P03LogArgument q11EdgeS000G001082P03LogK q11EdgeS000G001082P03LogPositive q11EdgeS000G001082P03LogValue q11EdgeS000G001082P03LogK_exact q11EdgeS000G001082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03LogArgument = N3.frac (309901293506721304808885030430359260047361) (97656508519318784834545249567006876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97656508519318784834545249567006876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97656508519318784834545249567006876562499 rfl
  have hInt7 : (0 : Int) * 97656508519318784834545249567006876562500 < (309901293506721304808885030430359260047361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309901293506721304808885030430359260047360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P03LogPositive.lo = N3.frac (317428328575) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G001082P03LogPositive.hi = N3.frac (1269713314305) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082P03LogValue.lo = N3.frac (317428328575) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G001082P03LogValue.hi = N3.frac (1269713314305) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317428328575 : Int) * 274877906944 = (317428328575 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G001082P03LogPositive.lo = q11EdgeS000G001082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269713314305 : Int) * 1099511627776 = (1269713314305 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082P03LogPositive.hi = q11EdgeS000G001082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P03AtanMagnitude : Rat := ((556687179353530731519 : Rat) / 823316543750000000)
def q11EdgeS000G001082P03AtanReduced : Rat := ((823316543750000000 : Rat) / 556687179353530731519)
def q11EdgeS000G001082P03AtanRatio : Rat := ((823316543750000000 : Rat) / 556687179353530731519)
def q11EdgeS000G001082P03AtanDown : Rat := ((406532675 : Rat) / 274877906944)
def q11EdgeS000G001082P03AtanUp : Rat := ((1626130701 : Rat) / 1099511627776)
def q11EdgeS000G001082P03AtanIndex : Nat := 0
theorem q11EdgeS000G001082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P03AtanArgument = q11EdgeS000G001082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P03AtanArgument = N3.frac (556687179353530731519) (823316543750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (823316543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823316543749999999 rfl
  have hInt5 : (0 : Int) * 823316543750000000 ≤ (556687179353530731519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556687179353530731519 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P03AtanMagnitude = N3.frac (556687179353530731519) (823316543750000000) := rfl
  have hInt8 : (823316543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (823316543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556687179353530731519 : Int) * 823316543750000000 = (556687179353530731519 : Int) * 823316543750000000 := rfl
  have hBridge11 : q11EdgeS000G001082P03AtanArgument = q11EdgeS000G001082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P03AtanMagnitude = q11EdgeS000G001082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P03AtanMagnitude = N3.frac (556687179353530731519) (823316543750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (823316543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823316543749999999 rfl
  have hInt5 : (1 : Int) * 823316543750000000 < (556687179353530731519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555863862809780731518 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (823316543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 823316543750000000 * (556687179353530731519 : Int) = (823316543750000000 : Int) * 1 * (556687179353530731519 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P03AtanMagnitude) = N3.frac (823316543750000000) (556687179353530731519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P03AtanReduced = N3.frac (823316543750000000) (556687179353530731519) := rfl
  have hInt14 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (823316543750000000 : Int) * 556687179353530731519 = (823316543750000000 : Int) * 556687179353530731519 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P03AtanMagnitude) = q11EdgeS000G001082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P03AtanIndex_exact : atIdx q11EdgeS000G001082P03AtanReduced = q11EdgeS000G001082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P03AtanReduced = N3.frac (823316543750000000) (556687179353530731519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556687179353530731519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556687179353530731518 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (823316543750000000 : Int) * 8 < (1 : Int) * 556687179353530731519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550100647003530731518 rfl
  have hBridge13 : q11EdgeS000G001082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P03AtanIndex]
theorem q11EdgeS000G001082P03AtanRatio_exact : (q11EdgeS000G001082P03AtanReduced - (q11EdgeS000G001082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P03AtanReduced * ((q11EdgeS000G001082P03AtanIndex : Rat) / 4)) = q11EdgeS000G001082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P03AtanReduced = N3.frac (823316543750000000) (556687179353530731519) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((823316543750000000 : Int) * 1 - (0 : Int) * 556687179353530731519) * (556687179353530731519 : Int) = (823316543750000000 : Int) * 556687179353530731519 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P03AtanReduced - ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (823316543750000000) (556687179353530731519) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (823316543750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556687179353530731519 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P03AtanReduced * ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P03AtanReduced * ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (823316543750000000 : Int) * 1 * (556687179353530731519 : Int) = (823316543750000000 : Int) * 556687179353530731519 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P03AtanReduced - ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P03AtanReduced * ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (823316543750000000) (556687179353530731519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P03AtanRatio = N3.frac (823316543750000000) (556687179353530731519) := rfl
  have hInt35 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556687179353530731519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (823316543750000000 : Int) * 556687179353530731519 = (823316543750000000 : Int) * 556687179353530731519 := rfl
  have hBridge38 : ((q11EdgeS000G001082P03AtanReduced - ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P03AtanReduced * ((q11EdgeS000G001082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P03AtanDown_exact : rdn q11EdgeS000G001082P03AtanRatio = q11EdgeS000G001082P03AtanDown := by
  have hBridge1 : q11EdgeS000G001082P03AtanRatio = N3.frac (823316543750000000) (556687179353530731519) := rfl
  have hInt2 : 0 < (556687179353530731519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1626130700 : Int) * 556687179353530731519 ≤ (823316543750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550290343283496466700 rfl
  have hInt4 : (823316543750000000 : Int) * 1099511627776 < ((1626130700 : Int)+1) * 556687179353530731519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6396836070034264818 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P03AtanRatio) = N3.frac (1626130700) 1099511627776 := root129_rdn_cert (1626130700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1626130700 : Int) * 274877906944 = (406532675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P03AtanRatio) = q11EdgeS000G001082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P03AtanUp_exact : rup q11EdgeS000G001082P03AtanRatio = q11EdgeS000G001082P03AtanUp := by
  have hBridge1 : q11EdgeS000G001082P03AtanRatio = N3.frac (823316543750000000) (556687179353530731519) := rfl
  have hInt2 : 0 < (556687179353530731519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1626130701 : Int)-1) * 556687179353530731519 < (823316543750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550290343283496466699 rfl
  have hInt4 : (823316543750000000 : Int) * 1099511627776 ≤ (1626130701 : Int) * 556687179353530731519 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6396836070034264819 rfl
  have hBridge5 : (rup q11EdgeS000G001082P03AtanRatio) = N3.frac (1626130701) 1099511627776 := root129_rup_cert (1626130701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P03AtanUp = N3.frac (1626130701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1626130701 : Int) * 1099511627776 = (1626130701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P03AtanRatio) = q11EdgeS000G001082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P03AtanH0 : Rat := ((1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G001082P03AtanH1 : Rat := ((7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G001082P03AtanH2 : Rat := ((298931421604679390849161191763700640921813035768474954853408912101835133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G001082P03AtanH3 : Rat := ((565189124786663631272452705189054060503154442479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G001082P03AtanH4 : Rat := ((831135013565714973709871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G001082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P03AtanP1 : Rat := ((165268815842655625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G001082P03AtanP2 : Rat := ((27313781490033618903737252344140625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G001082P03AtanP3 : Rat := ((4514116323042902118979965174612622496943908447265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G001082P03AtanP4 : Rat := ((746042659285303138881226440032383120803694413599409596557769775390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G001082P03AtanP5 : Rat := ((123297586868187840015399889299242186593241242257981927123349683040010094547271728515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G001082P03AtanP6 : Rat := ((20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G001082P03AtanH6_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 6 0 = q11EdgeS000G001082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P03AtanH5_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 5 1 = q11EdgeS000G001082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-165268815842655625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH6)) = q11EdgeS000G001082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P03AtanDown ^ 2) 5 0 q11EdgeS000G001082P03AtanH6 q11EdgeS000G001082P03AtanH5 q11EdgeS000G001082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0d0d06e8cf7d39b : q11EdgeS000G001082P03AtanH4 = N3.frac (831135013565714973709871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanH4_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 4 2 = q11EdgeS000G001082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH4 = N3.frac (831135013565714973709871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e0d0d06e8cf7d39b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-165268815842655625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-165268815842655625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH5) = N3.frac (-165268815842655625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-165268815842655625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831135013565714973709871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH5)) = N3.frac (831135013565714973709871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831135013565714973709871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831135013565714973709871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH5)) = q11EdgeS000G001082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P03AtanDown ^ 2) 4 1 q11EdgeS000G001082P03AtanH5 q11EdgeS000G001082P03AtanH4 q11EdgeS000G001082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_57aa225a43c9da13 : q11EdgeS000G001082P03AtanH3 = N3.frac (565189124786663631272452705189054060503154442479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanH3_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 3 3 = q11EdgeS000G001082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH3 = N3.frac (565189124786663631272452705189054060503154442479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57aa225a43c9da13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P03AtanH4 = N3.frac (831135013565714973709871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e0d0d06e8cf7d39b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-165268815842655625 : Int) * (831135013565714973709871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-137360699497375232648387563716214916174375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH4) = N3.frac (-137360699497375232648387563716214916174375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-137360699497375232648387563716214916174375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565189124786663631272452705189054060503154442479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH4)) = N3.frac (565189124786663631272452705189054060503154442479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565189124786663631272452705189054060503154442479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565189124786663631272452705189054060503154442479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH4)) = q11EdgeS000G001082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P03AtanDown ^ 2) 3 2 q11EdgeS000G001082P03AtanH4 q11EdgeS000G001082P03AtanH3 q11EdgeS000G001082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d093e48045a363e : q11EdgeS000G001082P03AtanH2 = N3.frac (298931421604679390849161191763700640921813035768474954853408912101835133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanH2_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 2 4 = q11EdgeS000G001082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH2 = N3.frac (298931421604679390849161191763700640921813035768474954853408912101835133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1d093e48045a363e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P03AtanH3 = N3.frac (565189124786663631272452705189054060503154442479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57aa225a43c9da13
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-165268815842655625 : Int) * (565189124786663631272452705189054060503154442479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-93408137380638821334304234604797495124317730982563413583668294375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH3) = N3.frac (-93408137380638821334304234604797495124317730982563413583668294375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-93408137380638821334304234604797495124317730982563413583668294375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298931421604679390849161191763700640921813035768474954853408912101835133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH3)) = N3.frac (298931421604679390849161191763700640921813035768474954853408912101835133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298931421604679390849161191763700640921813035768474954853408912101835133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298931421604679390849161191763700640921813035768474954853408912101835133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH3)) = q11EdgeS000G001082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P03AtanDown ^ 2) 2 3 q11EdgeS000G001082P03AtanH3 q11EdgeS000G001082P03AtanH2 q11EdgeS000G001082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00f6a05053a8a92f : q11EdgeS000G001082P03AtanH1 = N3.frac (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanH1_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 1 5 = q11EdgeS000G001082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH1 = N3.frac (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_00f6a05053a8a92f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P03AtanH2 = N3.frac (298931421604679390849161191763700640921813035768474954853408912101835133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1d093e48045a363e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-165268815842655625 : Int) * (298931421604679390849161191763700640921813035768474954853408912101835133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-9880808413353401056998465785478753942254912792375881986886601598471104392803868529014625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH2) = N3.frac (-9880808413353401056998465785478753942254912792375881986886601598471104392803868529014625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-9880808413353401056998465785478753942254912792375881986886601598471104392803868529014625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH2)) = N3.frac (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH2)) = q11EdgeS000G001082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P03AtanDown ^ 2) 1 4 q11EdgeS000G001082P03AtanH2 q11EdgeS000G001082P03AtanH1 q11EdgeS000G001082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2cd231a01903652b : q11EdgeS000G001082P03AtanH0 = N3.frac (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanH0_exact : hsum (-q11EdgeS000G001082P03AtanDown ^ 2) 0 6 = q11EdgeS000G001082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge8 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (-165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P03AtanH0 = N3.frac (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2cd231a01903652b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P03AtanH1 = N3.frac (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_00f6a05053a8a92f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-165268815842655625 : Int) * (7528875087723847221447118265895276204492284928076508006469188214212194812820899662185307687071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-1244288270375390220122476128762402059211037761349638871313564972183613433153667797022619329753664305731117924375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH1) = N3.frac (-1244288270375390220122476128762402059211037761349638871313564972183613433153667797022619329753664305731117924375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-1244288270375390220122476128762402059211037761349638871313564972183613433153667797022619329753664305731117924375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH1)) = N3.frac (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P03AtanDown ^ 2)) * q11EdgeS000G001082P03AtanH1)) = q11EdgeS000G001082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P03AtanDown ^ 2) 0 5 q11EdgeS000G001082P03AtanH1 q11EdgeS000G001082P03AtanH0 q11EdgeS000G001082P03AtanH1_exact hBridge33
theorem q11EdgeS000G001082P03AtanP0_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_337707b2b34aa470 : q11EdgeS000G001082P03AtanP1 = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanP1_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP1 = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_337707b2b34aa470
  have hBridge2 : q11EdgeS000G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge10 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (165268815842655625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03AtanP0 * (q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165268815842655625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (165268815842655625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P03AtanP0 * (q11EdgeS000G001082P03AtanDown ^ 2)) = q11EdgeS000G001082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03AtanDown ^ 2) 0 q11EdgeS000G001082P03AtanP0 q11EdgeS000G001082P03AtanP1 q11EdgeS000G001082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5bf32852fde68fe6 : q11EdgeS000G001082P03AtanP2 = N3.frac (27313781490033618903737252344140625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanP2_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP2 = N3.frac (27313781490033618903737252344140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5bf32852fde68fe6
  have hBridge2 : q11EdgeS000G001082P03AtanP1 = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_337707b2b34aa470
  have hBridge3 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge10 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165268815842655625 : Int) * (165268815842655625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (27313781490033618903737252344140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03AtanP1 * (q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (27313781490033618903737252344140625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27313781490033618903737252344140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (27313781490033618903737252344140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P03AtanP1 * (q11EdgeS000G001082P03AtanDown ^ 2)) = q11EdgeS000G001082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03AtanDown ^ 2) 1 q11EdgeS000G001082P03AtanP1 q11EdgeS000G001082P03AtanP2 q11EdgeS000G001082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32f2242f42d5f6b6 : q11EdgeS000G001082P03AtanP3 = N3.frac (4514116323042902118979965174612622496943908447265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanP3_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP3 = N3.frac (4514116323042902118979965174612622496943908447265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_32f2242f42d5f6b6
  have hBridge2 : q11EdgeS000G001082P03AtanP2 = N3.frac (27313781490033618903737252344140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5bf32852fde68fe6
  have hBridge3 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge10 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27313781490033618903737252344140625 : Int) * (165268815842655625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4514116323042902118979965174612622496943908447265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03AtanP2 * (q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (4514116323042902118979965174612622496943908447265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4514116323042902118979965174612622496943908447265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4514116323042902118979965174612622496943908447265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P03AtanP2 * (q11EdgeS000G001082P03AtanDown ^ 2)) = q11EdgeS000G001082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03AtanDown ^ 2) 2 q11EdgeS000G001082P03AtanP2 q11EdgeS000G001082P03AtanP3 q11EdgeS000G001082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8c47fe32f46f0de6 : q11EdgeS000G001082P03AtanP4 = N3.frac (746042659285303138881226440032383120803694413599409596557769775390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanP4_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP4 = N3.frac (746042659285303138881226440032383120803694413599409596557769775390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8c47fe32f46f0de6
  have hBridge2 : q11EdgeS000G001082P03AtanP3 = N3.frac (4514116323042902118979965174612622496943908447265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_32f2242f42d5f6b6
  have hBridge3 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge10 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4514116323042902118979965174612622496943908447265625 : Int) * (165268815842655625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (746042659285303138881226440032383120803694413599409596557769775390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03AtanP3 * (q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (746042659285303138881226440032383120803694413599409596557769775390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (746042659285303138881226440032383120803694413599409596557769775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (746042659285303138881226440032383120803694413599409596557769775390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P03AtanP3 * (q11EdgeS000G001082P03AtanDown ^ 2)) = q11EdgeS000G001082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03AtanDown ^ 2) 3 q11EdgeS000G001082P03AtanP3 q11EdgeS000G001082P03AtanP4 q11EdgeS000G001082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bda9b62e8fb3752 : q11EdgeS000G001082P03AtanP5 = N3.frac (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanP5_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP5 = N3.frac (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7bda9b62e8fb3752
  have hBridge2 : q11EdgeS000G001082P03AtanP4 = N3.frac (746042659285303138881226440032383120803694413599409596557769775390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8c47fe32f46f0de6
  have hBridge3 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge10 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (746042659285303138881226440032383120803694413599409596557769775390625 : Int) * (165268815842655625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03AtanP4 * (q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P03AtanP4 * (q11EdgeS000G001082P03AtanDown ^ 2)) = q11EdgeS000G001082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03AtanDown ^ 2) 4 q11EdgeS000G001082P03AtanP4 q11EdgeS000G001082P03AtanP5 q11EdgeS000G001082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_874b26587bda7031 : q11EdgeS000G001082P03AtanP6 = N3.frac (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanP6_exact : (q11EdgeS000G001082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P03AtanP6 = N3.frac (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_874b26587bda7031
  have hBridge2 : q11EdgeS000G001082P03AtanP5 = N3.frac (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7bda9b62e8fb3752
  have hBridge3 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (406532675 : Int) * (406532675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165268815842655625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P03AtanDown ^ 2) = (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanDown) := pow_two q11EdgeS000G001082P03AtanDown
  have hBridge10 : (q11EdgeS000G001082P03AtanDown ^ 2) = N3.frac (165268815842655625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123297586868187840015399889299242186593241242257981927123349683040010094547271728515625 : Int) * (165268815842655625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P03AtanP5 * (q11EdgeS000G001082P03AtanDown ^ 2)) = N3.frac (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P03AtanP5 * (q11EdgeS000G001082P03AtanDown ^ 2)) = q11EdgeS000G001082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P03AtanDown ^ 2) 5 q11EdgeS000G001082P03AtanP5 q11EdgeS000G001082P03AtanP6 q11EdgeS000G001082P03AtanP5_exact hBridge19
def q11EdgeS000G001082P03AtanSeries : QI := ⟨((681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Rat) / (9009 * 2 ^ 494)), ((681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G001082P03AtanShifted : QI := ⟨((681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Rat) / (9009 * 2 ^ 494)), ((681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G001082P03AtanPositive : QI := ⟨((68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G001082P03AtanValue : QI := ⟨((1725482696663 : Rat) / 1099511627776), ((1725482696665 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5844bc95a1f047a6 : q11EdgeS000G001082P03AtanSeries.lo = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_028a77f1eee2108f : q11EdgeS000G001082P03AtanSeries.hi = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanSeries_exact : atser q11EdgeS000G001082P03AtanRatio = q11EdgeS000G001082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P03AtanRatio q11EdgeS000G001082P03AtanDown q11EdgeS000G001082P03AtanUp q11EdgeS000G001082P03AtanH0 q11EdgeS000G001082P03AtanP6 q11EdgeS000G001082P03AtanSeries
    q11EdgeS000G001082P03AtanDown_exact q11EdgeS000G001082P03AtanUp_exact q11EdgeS000G001082P03AtanH0_exact q11EdgeS000G001082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03AtanDown = N3.frac (406532675) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082P03AtanUp = N3.frac (1626130701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P03AtanH0 = N3.frac (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2cd231a01903652b
  have hBridge7 : q11EdgeS000G001082P03AtanP6 = N3.frac (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_874b26587bda7031
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (406532675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406532675 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (406532675 : Int) * (1706598149093065505491615801861341510530456996114273309166639144506420640614539780939083384545373155028131343712239593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (693787910700852743897733762002961143364487351602800134056615832175906737704242501039079580367284207586775935410681191983201275 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanH0) = N3.frac (693787910700852743897733762002961143364487351602800134056615832175906737704242501039079580367284207586775935410681191983201275) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (406532675 : Int) * (20377246177962370640159338401193739918657603887198917157768532985478745169497166281819403171539306640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) = N3.frac (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) / (13 : Rat)) = N3.frac (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((693787910700852743897733762002961143364487351602800134056615832175906737704242501039079580367284207586775935410681191983201275 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanH0) - ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) / (13 : Rat))) = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((693787910700852743897733762002961143364487351602800134056615832175906737704242501039079580367284207586775935410681191983201275 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8284016397860568585685438266467514282386158117353374049251038745412410429399011413467845838229358196258544921875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (681474721348484016191998739832095683065629796497599366428973224099617301289763705691363944856526854009006981831440543646836306836252543973799000638575 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanH0) + ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) / (13 : Rat))) = N3.frac (681474721348484016191998739832095683065629796497599366428973224099617301289763705691363944856526854009006981831440543646836306836252543973799000638575) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1626130701 : Int) * 274877906944 - (406532675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G001082P03AtanUp - q11EdgeS000G001082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((681474721348484016191998739832095683065629796497599366428973224099617301289763705691363944856526854009006981831440543646836306836252543973799000638575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanH0) + ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P03AtanUp - q11EdgeS000G001082P03AtanDown)) = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P03AtanSeries.lo = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5844bc95a1f047a6
  have hBridge52 : q11EdgeS000G001082P03AtanSeries.hi = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_028a77f1eee2108f
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanH0) - ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) / (13 : Rat))) = q11EdgeS000G001082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanH0) + ((q11EdgeS000G001082P03AtanDown * q11EdgeS000G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P03AtanUp - q11EdgeS000G001082P03AtanDown)) = q11EdgeS000G001082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_759421a26b9f3dce : q11EdgeS000G001082P03AtanShifted.lo = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_767ee7613a1be4c7 : q11EdgeS000G001082P03AtanShifted.hi = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanShifted_exact : atanS q11EdgeS000G001082P03AtanReduced = q11EdgeS000G001082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P03AtanReduced q11EdgeS000G001082P03AtanRatio q11EdgeS000G001082P03AtanIndex q11EdgeS000G001082P03AtanSeries q11EdgeS000G001082P03AtanShifted
    q11EdgeS000G001082P03AtanIndex_exact q11EdgeS000G001082P03AtanRatio_exact q11EdgeS000G001082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03AtanSeries.lo = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5844bc95a1f047a6
  have hBridge5 : q11EdgeS000G001082P03AtanSeries.hi = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_028a77f1eee2108f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P03AtanSeries.lo) = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P03AtanSeries.hi) = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P03AtanShifted.lo = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_759421a26b9f3dce
  have hBridge17 : q11EdgeS000G001082P03AtanShifted.hi = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_767ee7613a1be4c7
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P03AtanSeries.lo) = q11EdgeS000G001082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P03AtanSeries.hi) = q11EdgeS000G001082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cce1c768933c3851 : q11EdgeS000G001082P03AtanPositive.lo = N3.frac (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3913d4399103f4a : q11EdgeS000G001082P03AtanPositive.hi = N3.frac (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P03AtanPositive_exact : atanP q11EdgeS000G001082P03AtanMagnitude = q11EdgeS000G001082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P03AtanMagnitude q11EdgeS000G001082P03AtanReduced q11EdgeS000G001082P03AtanShifted q11EdgeS000G001082P03AtanPositive
    q11EdgeS000G001082P03AtanReduced_exact q11EdgeS000G001082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03AtanMagnitude = N3.frac (556687179353530731519) (823316543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (823316543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823316543749999999 rfl
  have hInt7 : (1 : Int) * 823316543750000000 < (556687179353530731519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555863862809780731518 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P03AtanShifted.lo = N3.frac (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_759421a26b9f3dce
  have hBridge24 : q11EdgeS000G001082P03AtanShifted.hi = N3.frac (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_767ee7613a1be4c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (681474721767561780491462578357462606922463898897084487608624322024477794372539983874634465896248785265345923408202755304490834644458190442419124536431 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P03AtanShifted.hi) = N3.frac (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (681474721348484016191998739832095671583983069062851306668955786775642505902548555039587512594587152867406126684410724580401975050362083959455738919825 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P03AtanShifted.lo) = N3.frac (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P03AtanPositive.lo = N3.frac (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cce1c768933c3851
  have hBridge46 : q11EdgeS000G001082P03AtanPositive.hi = N3.frac (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3913d4399103f4a
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P03AtanShifted.hi) = q11EdgeS000G001082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P03AtanShifted.lo) = q11EdgeS000G001082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P03AtanValue_exact : atanI q11EdgeS000G001082P03AtanArgument = q11EdgeS000G001082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P03AtanArgument q11EdgeS000G001082P03AtanMagnitude q11EdgeS000G001082P03AtanPositive q11EdgeS000G001082P03AtanValue
    q11EdgeS000G001082P03AtanMagnitude_exact q11EdgeS000G001082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03AtanArgument = N3.frac (556687179353530731519) (823316543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (823316543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823316543749999999 rfl
  have hInt7 : (0 : Int) * 823316543750000000 ≤ (556687179353530731519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556687179353530731519 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P03AtanPositive.lo = N3.frac (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cce1c768933c3851
  have hBridge10 : q11EdgeS000G001082P03AtanPositive.hi = N3.frac (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3913d4399103f4a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725482696663 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19188321863388148206261357462174642016449547995982744408989390917139272427563900298876055619626304972678384779848100928216933251975175810922106530971384978296052645888 rfl
  have hInt13 : (68961279950630470970264797882312415997707587388656198544157464350366097285642565408720426692936442465657549370672674793721692290160386065581281065921333885620489477313 : Int) * 1099511627776 < ((1725482696663 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24755166714419311188296157292835725559314703046624638556776460722337249439666206688098690759278381227601116505265574486884771143172805692709718774628615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P03AtanPositive.lo) = N3.frac (1725482696663) 1099511627776 := root129_rdn_cert (1725482696663 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725482696665 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19188322104970031487967073206237344320784321671997962200365554301756853901526357016290793454068001905714844695707639537693226416258113271427759828266226466087675887615 rfl
  have hInt17 : (68961279950670437340523450398913360389191262187566503637970015591316823723068706776753915312070801392964357973928338669547698490623782516776640069466040277208472822591 : Int) * 1099511627776 ≤ (1725482696665 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24755166472837427906590441548773023254979929370609420765400297337719667965703749970683952924836684294564656589406035877408477978889868232204065477333773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G001082P03AtanPositive.hi) = N3.frac (1725482696665) 1099511627776 := root129_rup_cert (1725482696665 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P03AtanValue.lo = N3.frac (1725482696663) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P03AtanValue.hi = N3.frac (1725482696665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725482696663 : Int) * 1099511627776 = (1725482696663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P03AtanPositive.lo) = q11EdgeS000G001082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725482696665 : Int) * 1099511627776 = (1725482696665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P03AtanPositive.hi) = q11EdgeS000G001082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P03 : EV := ⟨⟨((-411594409639 : Rat) / 549755813888), ((-102898602409 : Rat) / 137438953472)⟩, ⟨((317428328575 : Rat) / 549755813888), ((1269713314305 : Rat) / 2199023255552)⟩, ⟨((1725482696663 : Rat) / 1099511627776), ((1725482696665 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P03AtU_exact : edge q11EdgeS000G001082P03U q11EdgeS000G001082Y = q11EdgeS000G001082P03 := by
  refine q11Edge082_exact q11EdgeS000G001082P03U q11EdgeS000G001082Y q11EdgeS000G001082P03LogArgument q11EdgeS000G001082P03AtanArgument q11EdgeS000G001082P03LogValue q11EdgeS000G001082P03AtanValue q11EdgeS000G001082P03
    q11EdgeS000G001082P03LogArgument_exact q11EdgeS000G001082P03AtanArgument_exact q11EdgeS000G001082P03LogValue_exact q11EdgeS000G001082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P03U = N3.frac (556687179353530731519) (312500413630636311250) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (312500413630636311250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312500413630636311249 rfl
  have hInt18 : (0 : Int) * 312500413630636311250 ≤ (556687179353530731519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556687179353530731519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P03LogValue.lo = N3.frac (317428328575) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G001082P03LogValue.hi = N3.frac (1269713314305) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317428328575 : Int) * (549755813888 : Int) = (317428328575 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) = N3.frac (317428328575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269713314305 : Int) * (2199023255552 : Int) = (1269713314305 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) = N3.frac (1269713314305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P03AtanValue.lo = N3.frac (1725482696663) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P03AtanValue.hi = N3.frac (1725482696665) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317428328575 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232327485313 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) - (1 : Rat)) = N3.frac (-232327485313) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556687179353530731519 : Int) * (-232327485313 : Int) * (171798919235847114302569840640000 : Int) = (-129333732485192807861674618680447 : Int) * 312500413630636311250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129333732485192807861674618680447) (171798919235847114302569840640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725482696663 : Int) * (4294972980896177857564246016 : Int) = (17757730626462635231328125 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.lo) = N3.frac (17757730626462635231328125) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129333732485192807861674618680447 : Int) * 4294972980896177857564246016 + (17757730626462635231328125 : Int) * 171798919235847114302569840640000) * (171798919235847114302569840640000 : Int) = (-128623423260134302452421493680447 : Int) * 171798919235847114302569840640000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.lo)) = N3.frac (-128623423260134302452421493680447) (171798919235847114302569840640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269713314305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929309941247 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929309941247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312500413630636311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556687179353530731519 : Int) * (-929309941247 : Int) * (687195676943388457210279362560000 : Int) = (-517334929937987795549930821064193 : Int) * 312500413630636311250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517334929937987795549930821064193) (687195676943388457210279362560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725482696665 : Int) * (4294972980896177857564246016 : Int) = (17757730626483218144921875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.hi) = N3.frac (17757730626483218144921875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517334929937987795549930821064193 : Int) * 4294972980896177857564246016 + (17757730626483218144921875 : Int) * 687195676943388457210279362560000) * (687195676943388457210279362560000 : Int) = (-514493693037750480646743321064193 : Int) * 687195676943388457210279362560000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.hi)) = N3.frac (-514493693037750480646743321064193) (687195676943388457210279362560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171798919235847114302569840640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-823188819278 : Int) * 171798919235847114302569840640000 ≤ (-128623423260134302452421493680447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121780457019708248136641704624128 rfl
  have hInt80 : (-128623423260134302452421493680447 : Int) * 1099511627776 < ((-823188819278 : Int)+1) * 171798919235847114302569840640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50018462216138866165928136015871 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.lo))) = N3.frac (-823188819278) 1099511627776 := root129_rdn_cert (-823188819278 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687195676943388457210279362560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-823188819272 : Int)-1) * 687195676943388457210279362560000 < (-514493693037750480646743321064193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115184561479817767698448601055231 rfl
  have hInt84 : (-514493693037750480646743321064193 : Int) * 1099511627776 ≤ (-823188819272 : Int) * 687195676943388457210279362560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572011115463570689511830761504768 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.hi))) = N3.frac (-823188819272) 1099511627776 := root129_rup_cert (-823188819272 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P03.g.lo = N3.frac (-411594409639) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-823188819278 : Int) * 549755813888 = (-411594409639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.lo))) = q11EdgeS000G001082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P03.g.hi = N3.frac (-102898602409) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-823188819272 : Int) * 137438953472 = (-102898602409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P03AtanValue.hi))) = q11EdgeS000G001082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P03.l.lo = N3.frac (317428328575) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317428328575 : Int) * 549755813888 = (317428328575 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.lo) = q11EdgeS000G001082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P03.l.hi = N3.frac (1269713314305) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269713314305 : Int) * 2199023255552 = (1269713314305 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P03LogValue.hi) = q11EdgeS000G001082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P03.a.lo = N3.frac (1725482696663) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725482696663 : Int) * 1099511627776 = (1725482696663 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P03AtanValue.lo = q11EdgeS000G001082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P03.a.hi = N3.frac (1725482696665) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725482696665 : Int) * 1099511627776 = (1725482696665 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P03AtanValue.hi = q11EdgeS000G001082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P03_exact : edge (q11EdgeS000G001082X - pinnedEdge 3) q11EdgeS000G001082Y = q11EdgeS000G001082P03 := by
  rw [q11EdgeS000G001082P03U_exact]
  exact q11EdgeS000G001082P03AtU_exact

end Li2Lean.P0.Q11Data
end
