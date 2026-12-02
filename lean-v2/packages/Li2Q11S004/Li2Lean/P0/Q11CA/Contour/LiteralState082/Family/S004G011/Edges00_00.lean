/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G011.Coordinates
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
def q11EdgeS004G011082P00U : Rat := ((10568092609956202869159 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082P00LogArgument : Rat := ((125699470769540899507644467818649903673367281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082P00AtanArgument : Rat := ((3522697536652067623053 : Rat) / 1247882177350000000000)
theorem q11EdgeS004G011082P00U_exact : q11EdgeS004G011082X - pinnedEdge 0 = q11EdgeS004G011082P00U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (8 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (10568092609956202869159 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 0) = N3.frac (10568092609956202869159) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P00U = N3.frac (10568092609956202869159) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10568092609956202869159 : Int) * 5534501224497244205000 = (10568092609956202869159 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 0) = q11EdgeS004G011082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P00LogArgument_exact : q11EdgeS004G011082P00U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P00LogArgument := by
  have hBridge1 : q11EdgeS004G011082P00U = N3.frac (10568092609956202869159) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10568092609956202869159 : Int) * (10568092609956202869159 : Int) * (30630703803961495498646065639406082025000000 : Int) = (111684581412610907830441967818649903673367281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082P00U * q11EdgeS004G011082P00U) = N3.frac (111684581412610907830441967818649903673367281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00U ^ 2) = (q11EdgeS004G011082P00U * q11EdgeS004G011082P00U) := pow_two q11EdgeS004G011082P00U
  have hBridge8 : (q11EdgeS004G011082P00U ^ 2) = N3.frac (111684581412610907830441967818649903673367281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((111684581412610907830441967818649903673367281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (125699470769540899507644467818649903673367281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P00U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (125699470769540899507644467818649903673367281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P00LogArgument = N3.frac (125699470769540899507644467818649903673367281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125699470769540899507644467818649903673367281 : Int) * 30630703803961495498646065639406082025000000 = (125699470769540899507644467818649903673367281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P00U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P00AtanArgument_exact : q11EdgeS004G011082P00U / q11EdgeS004G011082Y = q11EdgeS004G011082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P00U = N3.frac (10568092609956202869159) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10568092609956202869159 : Int) * 1106900244899448841 * (1247882177350000000000 : Int) = (3522697536652067623053 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P00U / q11EdgeS004G011082Y) = N3.frac (3522697536652067623053) (1247882177350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P00AtanArgument = N3.frac (3522697536652067623053) (1247882177350000000000) := rfl
  have hInt10 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3522697536652067623053 : Int) * 1247882177350000000000 = (3522697536652067623053 : Int) * 1247882177350000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P00U / q11EdgeS004G011082Y) = q11EdgeS004G011082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P00LogK : Int := 2
def q11EdgeS004G011082P00LogDown : Rat := ((1128018724291 : Rat) / 1099511627776)
def q11EdgeS004G011082P00LogUp : Rat := ((282004681073 : Rat) / 274877906944)
def q11EdgeS004G011082P00LogY : Rat := ((28507096515 : Rat) / 2227530352067)
theorem q11EdgeS004G011082P00LogK_exact : logRed q11EdgeS004G011082P00LogArgument = q11EdgeS004G011082P00LogK := by
  have hBridge1 : q11EdgeS004G011082P00LogArgument = N3.frac (125699470769540899507644467818649903673367281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7244174053506362242360106085049182630639121 : Int) * 125699470769540899507644467818649903673367281 + (-29727976559599076123520034021722606629975168 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P00LogArgument.num = (125699470769540899507644467818649903673367281 : Int) ∧ q11EdgeS004G011082P00LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (7244174053506362242360106085049182630639121) (-29727976559599076123520034021722606629975168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 125699470769540899507644467818649903673367281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (125699470769540899507644467818649903673367281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 125699470769540899507644467818649903673367281 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125699470769540899507644467818649903673367281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (125699470769540899507644467818649903673367281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P00LogArgument / pow2z (2 : Int)) = N3.frac (125699470769540899507644467818649903673367281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (122522815215845981994584262557624328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122522815215845981994584262557624328099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (125699470769540899507644467818649903673367281 : Int) * 3 ≤ (4 : Int) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112992848554761229455403646774547601379898157 rfl
  have hBridge42 : (q11EdgeS004G011082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (122522815215845981994584262557624328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122522815215845981994584262557624328099999999 rfl
  have hInt45 : (2 : Int) * 122522815215845981994584262557624328100000000 ≤ (125699470769540899507644467818649903673367281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132052781876930734533764878340701054820101843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 125699470769540899507644467818649903673367281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G011082P00LogDown_exact : rdn (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK) = q11EdgeS004G011082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogArgument = N3.frac (125699470769540899507644467818649903673367281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125699470769540899507644467818649903673367281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (125699470769540899507644467818649903673367281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK) = N3.frac (125699470769540899507644467818649903673367281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (122522815215845981994584262557624328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128018724291 : Int) * 122522815215845981994584262557624328100000000 ≤ (125699470769540899507644467818649903673367281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79137359988310245608612099581637074309197056 rfl
  have hInt18 : (125699470769540899507644467818649903673367281 : Int) * 1099511627776 < ((1128018724291 : Int)+1) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43385455227535736385972162975987253790802943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK)) = N3.frac (1128018724291) 1099511627776 := root129_rdn_cert (1128018724291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P00LogDown = N3.frac (1128018724291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128018724291 : Int) * 1099511627776 = (1128018724291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK)) = q11EdgeS004G011082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P00LogUp_exact : rup (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK) = q11EdgeS004G011082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogArgument = N3.frac (125699470769540899507644467818649903673367281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125699470769540899507644467818649903673367281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (125699470769540899507644467818649903673367281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK) = N3.frac (125699470769540899507644467818649903673367281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (122522815215845981994584262557624328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128018724292 : Int)-1) * 122522815215845981994584262557624328100000000 < (125699470769540899507644467818649903673367281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79137359988310245608612099581637074309197055 rfl
  have hInt18 : (125699470769540899507644467818649903673367281 : Int) * 1099511627776 ≤ (1128018724292 : Int) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43385455227535736385972162975987253790802944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK)) = N3.frac (1128018724292) 1099511627776 := root129_rup_cert (1128018724292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P00LogUp = N3.frac (282004681073) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128018724292 : Int) * 274877906944 = (282004681073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P00LogArgument / pow2z q11EdgeS004G011082P00LogK)) = q11EdgeS004G011082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P00LogY_exact : logCoordinate q11EdgeS004G011082P00LogDown = q11EdgeS004G011082P00LogY := by
  have hBridge1 : q11EdgeS004G011082P00LogDown = N3.frac (1128018724291) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1128018724291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28507096515 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P00LogDown - (1 : Rat)) = N3.frac (28507096515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1128018724291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2227530352067 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P00LogDown + (1 : Rat)) = N3.frac (2227530352067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28507096515 : Int) * 1099511627776 * (2227530352067 : Int) = (28507096515 : Int) * 1099511627776 * (2227530352067 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P00LogDown - (1 : Rat)) / (q11EdgeS004G011082P00LogDown + (1 : Rat))) = N3.frac (28507096515) (2227530352067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P00LogDown = ((q11EdgeS004G011082P00LogDown - (1 : Rat)) / (q11EdgeS004G011082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P00LogDown = N3.frac (28507096515) (2227530352067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt23 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28507096515 : Int) * 2227530352067 = (28507096515 : Int) * 2227530352067 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P00LogDown = q11EdgeS004G011082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P00LogH0 : Rat := ((231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348 : Rat) / 231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573)
def q11EdgeS004G011082P00LogH1 : Rat := ((46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237 : Rat) / 140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071)
def q11EdgeS004G011082P00LogH2 : Rat := ((9407696906766875930253541232074519641484369332174594983272068666818715329888 : Rat) / 47032981673205139467752244713247832240278670488783318331735669330061180975065)
def q11EdgeS004G011082P00LogH3 : Rat := ((270858539714006037301035535804546878034542369117031 : Rat) / 1895768255450559146692557777839288963866253065044317)
def q11EdgeS004G011082P00LogH4 : Rat := ((54588120054142502409204404 : Rat) / 491227255468593564146076411)
def q11EdgeS004G011082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P00LogP1 : Rat := ((812654551715525145225 : Rat) / 4961891469379732971172489)
def q11EdgeS004G011082P00LogP2 : Rat := ((660407420423961132756040571399257340300625 : Rat) / 24620366953903365541461789322588168361899390455121)
def q11EdgeS004G011082P00LogP3 : Rat := ((536683096194240479387833963673268349961904204270126948283265625 : Rat) / 122163588761571790825330505748695668156567975295541086575936803454704366169)
def q11EdgeS004G011082P00LogP4 : Rat := ((436137960951030555907131528434003717596304838783039926848058097097679075765375390625 : Rat) / 606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641)
def q11EdgeS004G011082P00LogP5 : Rat := ((354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625 : Rat) / 3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449)
def q11EdgeS004G011082P00LogP6 : Rat := ((288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625 : Rat) / 14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561)
theorem q11EdgeS004G011082P00LogH6_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 6 0 = q11EdgeS004G011082P00LogH6 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P00LogH5_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 5 1 = q11EdgeS004G011082P00LogH5 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812654551715525145225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4961891469379732971172489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH6)) = q11EdgeS004G011082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 5 0 q11EdgeS004G011082P00LogH6 q11EdgeS004G011082P00LogH5 q11EdgeS004G011082P00LogH6_exact hBridge32
theorem q11EdgeS004G011082P00LogH4_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 4 2 = q11EdgeS004G011082P00LogH4 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH4 = N3.frac (54588120054142502409204404) (491227255468593564146076411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54580806163177062682897379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812654551715525145225 : Int) * (1 : Int) * (54580806163177062682897379 : Int) = (812654551715525145225 : Int) * 4961891469379732971172489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH5) = N3.frac (812654551715525145225) (54580806163177062682897379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54580806163177062682897379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491227255468593564146076411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54580806163177062682897379 + (812654551715525145225 : Int) * 9) * (491227255468593564146076411 : Int) = (54588120054142502409204404 : Int) * 9 * 54580806163177062682897379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH5)) = N3.frac (54588120054142502409204404) (491227255468593564146076411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491227255468593564146076411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491227255468593564146076411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54588120054142502409204404 : Int) * 491227255468593564146076411 = (54588120054142502409204404 : Int) * 491227255468593564146076411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH5)) = q11EdgeS004G011082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 4 1 q11EdgeS004G011082P00LogH5 q11EdgeS004G011082P00LogH4 q11EdgeS004G011082P00LogH5_exact hBridge32
theorem q11EdgeS004G011082P00LogH3_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 3 3 = q11EdgeS004G011082P00LogH3 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH3 = N3.frac (270858539714006037301035535804546878034542369117031) (1895768255450559146692557777839288963866253065044317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P00LogH4 = N3.frac (54588120054142502409204404) (491227255468593564146076411) := rfl
  have hInt19 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491227255468593564146076411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270824036492937020956079682548469851980893295006331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812654551715525145225 : Int) * (54588120054142502409204404 : Int) * (270824036492937020956079682548469851980893295006331 : Int) = (4929031581288049279407608011003721949867730100 : Int) * 4961891469379732971172489 * 491227255468593564146076411 := rfl
  have hBridge23 : ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH4) = N3.frac (4929031581288049279407608011003721949867730100) (270824036492937020956079682548469851980893295006331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270824036492937020956079682548469851980893295006331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1895768255450559146692557777839288963866253065044317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270824036492937020956079682548469851980893295006331 + (4929031581288049279407608011003721949867730100 : Int) * 7) * (1895768255450559146692557777839288963866253065044317 : Int) = (270858539714006037301035535804546878034542369117031 : Int) * 7 * 270824036492937020956079682548469851980893295006331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH4)) = N3.frac (270858539714006037301035535804546878034542369117031) (1895768255450559146692557777839288963866253065044317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1895768255450559146692557777839288963866253065044317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1895768255450559146692557777839288963866253065044317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270858539714006037301035535804546878034542369117031 : Int) * 1895768255450559146692557777839288963866253065044317 = (270858539714006037301035535804546878034542369117031 : Int) * 1895768255450559146692557777839288963866253065044317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH4)) = q11EdgeS004G011082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 3 2 q11EdgeS004G011082P00LogH4 q11EdgeS004G011082P00LogH3 q11EdgeS004G011082P00LogH4_exact hBridge32
theorem q11EdgeS004G011082P00LogH2_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 2 4 = q11EdgeS004G011082P00LogH2 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH2 = N3.frac (9407696906766875930253541232074519641484369332174594983272068666818715329888) (47032981673205139467752244713247832240278670488783318331735669330061180975065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P00LogH3 = N3.frac (270858539714006037301035535804546878034542369117031) (1895768255450559146692557777839288963866253065044317) := rfl
  have hInt19 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1895768255450559146692557777839288963866253065044317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9406596334641027893550448942649566448055734097756663666347133866012236195013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812654551715525145225 : Int) * (270858539714006037301035535804546878034542369117031 : Int) * (9406596334641027893550448942649566448055734097756663666347133866012236195013 : Int) = (220114425169607340618457884990638685727046883586263384986960161295826975 : Int) * 4961891469379732971172489 * 1895768255450559146692557777839288963866253065044317 := rfl
  have hBridge23 : ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH3) = N3.frac (220114425169607340618457884990638685727046883586263384986960161295826975) (9406596334641027893550448942649566448055734097756663666347133866012236195013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9406596334641027893550448942649566448055734097756663666347133866012236195013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47032981673205139467752244713247832240278670488783318331735669330061180975065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9406596334641027893550448942649566448055734097756663666347133866012236195013 + (220114425169607340618457884990638685727046883586263384986960161295826975 : Int) * 5) * (47032981673205139467752244713247832240278670488783318331735669330061180975065 : Int) = (9407696906766875930253541232074519641484369332174594983272068666818715329888 : Int) * 5 * 9406596334641027893550448942649566448055734097756663666347133866012236195013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH3)) = N3.frac (9407696906766875930253541232074519641484369332174594983272068666818715329888) (47032981673205139467752244713247832240278670488783318331735669330061180975065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47032981673205139467752244713247832240278670488783318331735669330061180975065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47032981673205139467752244713247832240278670488783318331735669330061180975065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9407696906766875930253541232074519641484369332174594983272068666818715329888 : Int) * 47032981673205139467752244713247832240278670488783318331735669330061180975065 = (9407696906766875930253541232074519641484369332174594983272068666818715329888 : Int) * 47032981673205139467752244713247832240278670488783318331735669330061180975065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH3)) = q11EdgeS004G011082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 2 3 q11EdgeS004G011082P00LogH3 q11EdgeS004G011082P00LogH2 q11EdgeS004G011082P00LogH3_exact hBridge32
theorem q11EdgeS004G011082P00LogH1_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 1 5 = q11EdgeS004G011082P00LogH1 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH1 = N3.frac (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237) (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P00LogH2 = N3.frac (9407696906766875930253541232074519641484369332174594983272068666818715329888) (47032981673205139467752244713247832240278670488783318331735669330061180975065) := rfl
  have hInt19 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47032981673205139467752244713247832240278670488783318331735669330061180975065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46674510108753980257172494865330633990863130523042003633535933770224802845068118190197606482664597357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812654551715525145225 : Int) * (9407696906766875930253541232074519641484369332174594983272068666818715329888 : Int) * (46674510108753980257172494865330633990863130523042003633535933770224802845068118190197606482664597357 : Int) = (1529041542488833623244010210265145523788361445530346728141915762747207016663716589090808996596960 : Int) * 4961891469379732971172489 * 47032981673205139467752244713247832240278670488783318331735669330061180975065 := rfl
  have hBridge23 : ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH2) = N3.frac (1529041542488833623244010210265145523788361445530346728141915762747207016663716589090808996596960) (46674510108753980257172494865330633990863130523042003633535933770224802845068118190197606482664597357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46674510108753980257172494865330633990863130523042003633535933770224802845068118190197606482664597357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46674510108753980257172494865330633990863130523042003633535933770224802845068118190197606482664597357 + (1529041542488833623244010210265145523788361445530346728141915762747207016663716589090808996596960 : Int) * 3) * (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 : Int) = (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237 : Int) * 3 * 46674510108753980257172494865330633990863130523042003633535933770224802845068118190197606482664597357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH2)) = N3.frac (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237) (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237 : Int) * 140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 = (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237 : Int) * 140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH2)) = q11EdgeS004G011082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 1 4 q11EdgeS004G011082P00LogH2 q11EdgeS004G011082P00LogH1 q11EdgeS004G011082P00LogH2_exact hBridge32
theorem q11EdgeS004G011082P00LogH0_exact : hsum (q11EdgeS004G011082P00LogY ^ 2) 0 6 = q11EdgeS004G011082P00LogH0 := by
  have hBridge1 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt2 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge6 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge8 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P00LogH0 = N3.frac (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348) (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P00LogH1 = N3.frac (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237) (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071) := rfl
  have hInt19 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (812654551715525145225 : Int) * (46679097233381446758042226895961429427434495607378594673720359517513044466118109339964878909654388237 : Int) * (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) = (12644660278893003217924788982182142993695056622263126736742467932911103840687992977029702601191785105382970794945985572775 : Int) * 4961891469379732971172489 * 140023530326261940771517484595991901972589391569126010900607801310674408535204354570592819447993792071 := rfl
  have hBridge23 : ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH1) = N3.frac (12644660278893003217924788982182142993695056622263126736742467932911103840687992977029702601191785105382970794945985572775) (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 + (12644660278893003217924788982182142993695056622263126736742467932911103840687992977029702601191785105382970794945985572775 : Int) * 1) * (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) = (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348 : Int) * 1 * 231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH1)) = N3.frac (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348) (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348 : Int) * 231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 = (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348 : Int) * 231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P00LogY ^ 2) * q11EdgeS004G011082P00LogH1)) = q11EdgeS004G011082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 0 5 q11EdgeS004G011082P00LogH1 q11EdgeS004G011082P00LogH0 q11EdgeS004G011082P00LogH1_exact hBridge32
theorem q11EdgeS004G011082P00LogP0_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P00LogP0 := by
  have hBridge1 : q11EdgeS004G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P00LogP1_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P00LogP1 := by
  have hBridge1 : q11EdgeS004G011082P00LogP1 = N3.frac (812654551715525145225) (4961891469379732971172489) := rfl
  have hBridge2 : q11EdgeS004G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt4 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge8 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge10 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (812654551715525145225 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 1 * 4961891469379732971172489 := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogP0 * (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812654551715525145225 : Int) * 4961891469379732971172489 = (812654551715525145225 : Int) * 4961891469379732971172489 := rfl
  have hBridge19 : (q11EdgeS004G011082P00LogP0 * (q11EdgeS004G011082P00LogY ^ 2)) = q11EdgeS004G011082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 0 q11EdgeS004G011082P00LogP0 q11EdgeS004G011082P00LogP1 q11EdgeS004G011082P00LogP0_exact hBridge19
theorem q11EdgeS004G011082P00LogP2_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P00LogP2 := by
  have hBridge1 : q11EdgeS004G011082P00LogP2 = N3.frac (660407420423961132756040571399257340300625) (24620366953903365541461789322588168361899390455121) := rfl
  have hBridge2 : q11EdgeS004G011082P00LogP1 = N3.frac (812654551715525145225) (4961891469379732971172489) := rfl
  have hBridge3 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt4 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge8 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge10 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge9.trans hBridge8
  have hInt11 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24620366953903365541461789322588168361899390455121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812654551715525145225 : Int) * (812654551715525145225 : Int) * (24620366953903365541461789322588168361899390455121 : Int) = (660407420423961132756040571399257340300625 : Int) * 4961891469379732971172489 * 4961891469379732971172489 := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogP1 * (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (660407420423961132756040571399257340300625) (24620366953903365541461789322588168361899390455121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24620366953903365541461789322588168361899390455121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24620366953903365541461789322588168361899390455121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (660407420423961132756040571399257340300625 : Int) * 24620366953903365541461789322588168361899390455121 = (660407420423961132756040571399257340300625 : Int) * 24620366953903365541461789322588168361899390455121 := rfl
  have hBridge19 : (q11EdgeS004G011082P00LogP1 * (q11EdgeS004G011082P00LogY ^ 2)) = q11EdgeS004G011082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 1 q11EdgeS004G011082P00LogP1 q11EdgeS004G011082P00LogP2 q11EdgeS004G011082P00LogP1_exact hBridge19
theorem q11EdgeS004G011082P00LogP3_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P00LogP3 := by
  have hBridge1 : q11EdgeS004G011082P00LogP3 = N3.frac (536683096194240479387833963673268349961904204270126948283265625) (122163588761571790825330505748695668156567975295541086575936803454704366169) := rfl
  have hBridge2 : q11EdgeS004G011082P00LogP2 = N3.frac (660407420423961132756040571399257340300625) (24620366953903365541461789322588168361899390455121) := rfl
  have hBridge3 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt4 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge8 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge10 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge9.trans hBridge8
  have hInt11 : (24620366953903365541461789322588168361899390455121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122163588761571790825330505748695668156567975295541086575936803454704366169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (660407420423961132756040571399257340300625 : Int) * (812654551715525145225 : Int) * (122163588761571790825330505748695668156567975295541086575936803454704366169 : Int) = (536683096194240479387833963673268349961904204270126948283265625 : Int) * 24620366953903365541461789322588168361899390455121 * 4961891469379732971172489 := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogP2 * (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (536683096194240479387833963673268349961904204270126948283265625) (122163588761571790825330505748695668156567975295541086575936803454704366169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122163588761571790825330505748695668156567975295541086575936803454704366169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122163588761571790825330505748695668156567975295541086575936803454704366169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (536683096194240479387833963673268349961904204270126948283265625 : Int) * 122163588761571790825330505748695668156567975295541086575936803454704366169 = (536683096194240479387833963673268349961904204270126948283265625 : Int) * 122163588761571790825330505748695668156567975295541086575936803454704366169 := rfl
  have hBridge19 : (q11EdgeS004G011082P00LogP2 * (q11EdgeS004G011082P00LogY ^ 2)) = q11EdgeS004G011082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 2 q11EdgeS004G011082P00LogP2 q11EdgeS004G011082P00LogP3 q11EdgeS004G011082P00LogP2_exact hBridge19
theorem q11EdgeS004G011082P00LogP4_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P00LogP4 := by
  have hBridge1 : q11EdgeS004G011082P00LogP4 = N3.frac (436137960951030555907131528434003717596304838783039926848058097097679075765375390625) (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641) := rfl
  have hBridge2 : q11EdgeS004G011082P00LogP3 = N3.frac (536683096194240479387833963673268349961904204270126948283265625) (122163588761571790825330505748695668156567975295541086575936803454704366169) := rfl
  have hBridge3 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt4 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge8 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge10 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge9.trans hBridge8
  have hInt11 : (122163588761571790825330505748695668156567975295541086575936803454704366169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (536683096194240479387833963673268349961904204270126948283265625 : Int) * (812654551715525145225 : Int) * (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 : Int) = (436137960951030555907131528434003717596304838783039926848058097097679075765375390625 : Int) * 122163588761571790825330505748695668156567975295541086575936803454704366169 * 4961891469379732971172489 := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogP3 * (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (436137960951030555907131528434003717596304838783039926848058097097679075765375390625) (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436137960951030555907131528434003717596304838783039926848058097097679075765375390625 : Int) * 606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 = (436137960951030555907131528434003717596304838783039926848058097097679075765375390625 : Int) * 606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 := rfl
  have hBridge19 : (q11EdgeS004G011082P00LogP3 * (q11EdgeS004G011082P00LogY ^ 2)) = q11EdgeS004G011082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 3 q11EdgeS004G011082P00LogP3 q11EdgeS004G011082P00LogP4 q11EdgeS004G011082P00LogP3_exact hBridge19
theorem q11EdgeS004G011082P00LogP5_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P00LogP5 := by
  have hBridge1 : q11EdgeS004G011082P00LogP5 = N3.frac (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625) (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449) := rfl
  have hBridge2 : q11EdgeS004G011082P00LogP4 = N3.frac (436137960951030555907131528434003717596304838783039926848058097097679075765375390625) (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641) := rfl
  have hBridge3 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt4 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge8 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge10 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge9.trans hBridge8
  have hInt11 : (606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436137960951030555907131528434003717596304838783039926848058097097679075765375390625 : Int) * (812654551715525145225 : Int) * (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 : Int) = (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625 : Int) * 606162468944856886456785647601696545335884811987558488747219919093828608377508028444124759515124641 * 4961891469379732971172489 := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogP4 * (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625) (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625 : Int) * 3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 = (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625 : Int) * 3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 := rfl
  have hBridge19 : (q11EdgeS004G011082P00LogP4 * (q11EdgeS004G011082P00LogY ^ 2)) = q11EdgeS004G011082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 4 q11EdgeS004G011082P00LogP4 q11EdgeS004G011082P00LogP5 q11EdgeS004G011082P00LogP4_exact hBridge19
theorem q11EdgeS004G011082P00LogP6_exact : (q11EdgeS004G011082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P00LogP6 := by
  have hBridge1 : q11EdgeS004G011082P00LogP6 = N3.frac (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625) (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561) := rfl
  have hBridge2 : q11EdgeS004G011082P00LogP5 = N3.frac (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625) (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449) := rfl
  have hBridge3 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hInt4 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge8 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge10 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge9.trans hBridge8
  have hInt11 : (3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354429499142782947245611887566341792751472634881644605861386354043758938893260091112272988778594228515625 : Int) * (812654551715525145225 : Int) * (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 : Int) = (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625 : Int) * 3007712383715642691681508440766372694790894341537736167431616449321712246489897399664474003457641517393225064006242745201449 * 4961891469379732971172489 := rfl
  have hBridge15 : (q11EdgeS004G011082P00LogP5 * (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625) (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625 : Int) * 14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 = (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625 : Int) * 14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 := rfl
  have hBridge19 : (q11EdgeS004G011082P00LogP5 * (q11EdgeS004G011082P00LogY ^ 2)) = q11EdgeS004G011082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00LogY ^ 2) 5 q11EdgeS004G011082P00LogP5 q11EdgeS004G011082P00LogP6 q11EdgeS004G011082P00LogP5_exact hBridge19
def q11EdgeS004G011082P00LogPositive : QI := ⟨((388097644875 : Rat) / 274877906944), ((776195289751 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P00LogPositive_exact : logPos q11EdgeS004G011082P00LogArgument q11EdgeS004G011082P00LogK = q11EdgeS004G011082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P00LogArgument q11EdgeS004G011082P00LogK q11EdgeS004G011082P00LogDown q11EdgeS004G011082P00LogUp q11EdgeS004G011082P00LogY q11EdgeS004G011082P00LogH0 q11EdgeS004G011082P00LogP6 q11EdgeS004G011082P00LogPositive
    q11EdgeS004G011082P00LogDown_exact q11EdgeS004G011082P00LogUp_exact q11EdgeS004G011082P00LogY_exact q11EdgeS004G011082P00LogH0_exact q11EdgeS004G011082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P00LogDown = N3.frac (1128018724291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P00LogUp = N3.frac (282004681073) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G011082P00LogY = N3.frac (28507096515) (2227530352067) := rfl
  have hBridge7 : q11EdgeS004G011082P00LogH0 = N3.frac (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348) (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573) := rfl
  have hBridge8 : q11EdgeS004G011082P00LogP6 = N3.frac (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625) (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1128018724291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128018724290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2227530352067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227530352066 rfl
  have hInt15 : (0 : Int) * 2227530352067 ≤ (28507096515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28507096515 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G011082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28507096515 : Int) * (231606498206383380262694074727992879641892559355027948018971209065704754083562787767141527968839588624383712899275637366084348 : Int) * (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) = (6602428797870545410240566042189515392184209826794147864699215307842288401154464765940364883472282065468202586013701067983106896066847220 : Int) * 2227530352067 * 231593853546104487259476149939010697498898864298405684892234466597771842979722099774164498266238396839278329928480691380511573 := rfl
  have hBridge21 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0) = N3.frac (6602428797870545410240566042189515392184209826794147864699215307842288401154464765940364883472282065468202586013701067983106896066847220) (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6602428797870545410240566042189515392184209826794147864699215307842288401154464765940364883472282065468202586013701067983106896066847220 : Int) * (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) = (13204857595741090820481132084379030784368419653588295729398430615684576802308929531880729766944564130936405172027402135966213792133694440 : Int) * 1 * 515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) = N3.frac (13204857595741090820481132084379030784368419653588295729398430615684576802308929531880729766944564130936405172027402135966213792133694440) (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33243534711059780691090212235402828704624843099344540662126837989581497868882527499202684555509094715723158940471686288345845206902201731460262045476081725821587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28507096515 : Int) * (288028745740636379730503196549057931895876131769014144724159053078764312035532597025555123752102393261205061589364414306640625 : Int) * (33243534711059780691090212235402828704624843099344540662126837989581497868882527499202684555509094715723158940471686288345845206902201731460262045476081725821587 : Int) = (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * 2227530352067 * 14923942419106429553607304317131540174576723301882038822562693138319938559748563917974182904873308977069618505924637496678606197786496027152031736561 := rfl
  have hBridge31 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) = N3.frac (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875) (33243534711059780691090212235402828704624843099344540662126837989581497868882527499202684555509094715723158940471686288345845206902201731460262045476081725821587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2227530352067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28507096515 : Int) * (28507096515 : Int) * (4961891469379732971172489 : Int) = (812654551715525145225 : Int) * 2227530352067 * 2227530352067 := rfl
  have hBridge36 : (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) = N3.frac (812654551715525145225) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G011082P00LogY ^ 2) = (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogY) := pow_two q11EdgeS004G011082P00LogY
  have hBridge38 : (q11EdgeS004G011082P00LogY ^ 2) = N3.frac (812654551715525145225) (4961891469379732971172489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4961891469379732971172489 - (812654551715525145225 : Int) * 1) * (4961891469379732971172489 : Int) = (4961078814828017446027264 : Int) * 1 * 4961891469379732971172489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2)) = N3.frac (4961078814828017446027264) (4961891469379732971172489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33243534711059780691090212235402828704624843099344540662126837989581497868882527499202684555509094715723158940471686288345845206902201731460262045476081725821587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4961891469379732971172489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33238090111965912785285994762521295361976328342104845088823719003396434897626239844425102424450910434672986915673904324636990298823179891296202264120522191142912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4961078814828017446027264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * 4961891469379732971172489 * (33238090111965912785285994762521295361976328342104845088823719003396434897626239844425102424450910434672986915673904324636990298823179891296202264120522191142912 : Int) = (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * 33243534711059780691090212235402828704624843099344540662126837989581497868882527499202684555509094715723158940471686288345845206902201731460262045476081725821587 * (4961078814828017446027264 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))) = N3.frac (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875) (33238090111965912785285994762521295361976328342104845088823719003396434897626239844425102424450910434672986915673904324636990298823179891296202264120522191142912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33238090111965912785285994762521295361976328342104845088823719003396434897626239844425102424450910434672986915673904324636990298823179891296202264120522191142912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * (16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 : Int) = (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * 1 * 33238090111965912785285994762521295361976328342104845088823719003396434897626239844425102424450910434672986915673904324636990298823179891296202264120522191142912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2)))) = N3.frac (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875) (16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G011082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G011082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G011082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((282004681073 : Int) * 1099511627776 - (1128018724291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G011082P00LogUp - q11EdgeS004G011082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128018724291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1128018724291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1128018724291 : Int) = (1 : Int) * 1099511627776 * (1128018724291 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G011082P00LogUp - q11EdgeS004G011082P00LogDown) / q11EdgeS004G011082P00LogDown) = N3.frac (1) (1128018724291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13204857595741090820481132084379030784368419653588295729398430615684576802308929531880729766944564130936405172027402135966213792133694440 : Int) * 16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 - (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * 515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391) * (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 : Int) = (32755169635525977380158406466763241225839417814015226659981758608641129045951109123614837323439131000929197176114921725521618292909670801200023556256089933621705 : Int) * 515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 * 16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) = N3.frac (32755169635525977380158406466763241225839417814015226659981758608641129045951109123614837323439131000929197176114921725521618292909670801200023556256089933621705) (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G011082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (610192522673934765927081488779578147619289703927534358939987746062642452029519192700560781164817834727721212507937105416547835590692723185970204910583545856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((32755169635525977380158406466763241225839417814015226659981758608641129045951109123614837323439131000929197176114921725521618292909670801200023556256089933621705 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112) * (610192522673934765927081488779578147619289703927534358939987746062642452029519192700560781164817834727721212507937105416547835590692723185970204910583545856000000000000000000000 : Int) = (861525335385862263559168854856123577131335530448448705864395061382949060085125320504069176471567609431746696059466316977216749281121477280682968998655068601978465691815155080029 : Int) * 1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogK : Rat) * L2.lo)) = N3.frac (861525335385862263559168854856123577131335530448448705864395061382949060085125320504069176471567609431746696059466316977216749281121477280682968998655068601978465691815155080029) (610192522673934765927081488779578147619289703927534358939987746062642452029519192700560781164817834727721212507937105416547835590692723185970204910583545856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13204857595741090820481132084379030784368419653588295729398430615684576802308929531880729766944564130936405172027402135966213792133694440 : Int) * 16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 + (8210863253922716434497644313540009396882037818824143910051780178327342140134503852836101834253951858859658295934530656145851102294921875 : Int) * 515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391) * (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 : Int) = (32755169635525977380159670939704345324170330451239511821428878442465227964113257097762299734128711714522533935797396834107882680287244718921070017325843351590455 : Int) * 515882338126107364921469424255634179577401423535454072214793304334846665070359811251765146013766427211151318279792377401242516467257971391 * 16619045055982956392642997381260647680988164171052422544411859501698217448813119922212551212225455217336493457836952162318495149411589945648101132060261095571456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) = N3.frac (32755169635525977380159670939704345324170330451239511821428878442465227964113257097762299734128711714522533935797396834107882680287244718921070017325843351590455) (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128018724291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16198309738109970154854567067811011030836565078114386530629280780136237260235572582409701814447595591581139193081586284791444639299904124239288445172659548848128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32755169635525977380159670939704345324170330451239511821428878442465227964113257097762299734128711714522533935797396834107882680287244718921070017325843351590455 : Int) * 1128018724291 + (1 : Int) * 1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112) * (16198309738109970154854567067811011030836565078114386530629280780136237260235572582409701814447595591581139193081586284791444639299904124239288445172659548848128 : Int) = (414622400464055881504145838081506824079956736697369287232660403165083271433246115507646234549463196787547483797121296786703901803224795833579450779603841132953 : Int) * 1279666469310687642233510798357069871436088641171036535919713181630762743558610234010366443341360051734909996253445316498524126504692425814903787168640104359002112 * 1128018724291 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogUp - q11EdgeS004G011082P00LogDown) / q11EdgeS004G011082P00LogDown)) = N3.frac (414622400464055881504145838081506824079956736697369287232660403165083271433246115507646234549463196787547483797121296786703901803224795833579450779603841132953) (16198309738109970154854567067811011030836565078114386530629280780136237260235572582409701814447595591581139193081586284791444639299904124239288445172659548848128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G011082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16198309738109970154854567067811011030836565078114386530629280780136237260235572582409701814447595591581139193081586284791444639299904124239288445172659548848128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7723955983214364125659259351640229716699869669968789353670730962818258886449610034184313685630605502882546993771355764766428298616363584632534239374475264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((414622400464055881504145838081506824079956736697369287232660403165083271433246115507646234549463196787547483797121296786703901803224795833579450779603841132953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16198309738109970154854567067811011030836565078114386530629280780136237260235572582409701814447595591581139193081586284791444639299904124239288445172659548848128) * (7723955983214364125659259351640229716699869669968789353670730962818258886449610034184313685630605502882546993771355764766428298616363584632534239374475264000000000000000000000 : Int) = (10905383992232951967075604607663736736859422734011977154545834832813872021812460069478315173938525702490469981236049111314977996744412090354561208832472021346078539841439550829 : Int) * 16198309738109970154854567067811011030836565078114386530629280780136237260235572582409701814447595591581139193081586284791444639299904124239288445172659548848128 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogUp - q11EdgeS004G011082P00LogDown) / q11EdgeS004G011082P00LogDown)) + ((q11EdgeS004G011082P00LogK : Rat) * L2.hi)) = N3.frac (10905383992232951967075604607663736736859422734011977154545834832813872021812460069478315173938525702490469981236049111314977996744412090354561208832472021346078539841439550829) (7723955983214364125659259351640229716699869669968789353670730962818258886449610034184313685630605502882546993771355764766428298616363584632534239374475264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (610192522673934765927081488779578147619289703927534358939987746062642452029519192700560781164817834727721212507937105416547835590692723185970204910583545856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552390579500 : Int) * 610192522673934765927081488779578147619289703927534358939987746062642452029519192700560781164817834727721212507937105416547835590692723185970204910583545856000000000000000000000 ≤ (861525335385862263559168854856123577131335530448448705864395061382949060085125320504069176471567609431746696059466316977216749281121477280682968998655068601978465691815155080029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17269640534787782246248224840928761749758357993068229617399338079119609587088006536858963834462355614603646315888525950951958576160613837242798753627914906651122148561339285504 rfl
  have hInt114 : (861525335385862263559168854856123577131335530448448705864395061382949060085125320504069176471567609431746696059466316977216749281121477280682968998655068601978465691815155080029 : Int) * 1099511627776 < ((1552390579500 : Int)+1) * 610192522673934765927081488779578147619289703927534358939987746062642452029519192700560781164817834727721212507937105416547835590692723185970204910583545856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592922882139146983680833263938649385869531345934466129322588407983522842442431186163701817330355479113117566192048579465595877014532109348727406156955630949348877851438660714495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogK : Rat) * L2.lo))) = N3.frac (1552390579500) 1099511627776 := root129_rdn_cert (1552390579500 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7723955983214364125659259351640229716699869669968789353670730962818258886449610034184313685630605502882546993771355764766428298616363584632534239374475264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552390579502 : Int)-1) * 7723955983214364125659259351640229716699869669968789353670730962818258886449610034184313685630605502882546993771355764766428298616363584632534239374475264000000000000000000000 < (10905383992232951967075604607663736736859422734011977154545834832813872021812460069478315173938525702490469981236049111314977996744412090354561208832472021346078539841439550829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23404565516372072491279218562734103186758946510294116320648257009071388253229751048154861553892596532121712817012651050024468864897708851673847453870711402469471100080226303 rfl
  have hInt118 : (10905383992232951967075604607663736736859422734011977154545834832813872021812460069478315173938525702490469981236049111314977996744412090354561208832472021346078539841439550829 : Int) * 1099511627776 ≤ (1552390579502 : Int) * 7723955983214364125659259351640229716699869669968789353670730962818258886449610034184313685630605502882546993771355764766428298616363584632534239374475264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7700551417697992053167980133077495613513110723458495237350082705809187498196380283136158824076712906350425280954343113716403829751465875780860391920604552597530528899919773696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogUp - q11EdgeS004G011082P00LogDown) / q11EdgeS004G011082P00LogDown)) + ((q11EdgeS004G011082P00LogK : Rat) * L2.hi))) = N3.frac (1552390579502) 1099511627776 := root129_rup_cert (1552390579502 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G011082P00LogPositive.lo = N3.frac (388097644875) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G011082P00LogPositive.hi = N3.frac (776195289751) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552390579500 : Int) * 274877906944 = (388097644875 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogK : Rat) * L2.lo))) = q11EdgeS004G011082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552390579502 : Int) * 549755813888 = (776195289751 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P00LogY * q11EdgeS004G011082P00LogP6) / ((1 : Rat) - (q11EdgeS004G011082P00LogY ^ 2))))) + ((q11EdgeS004G011082P00LogUp - q11EdgeS004G011082P00LogDown) / q11EdgeS004G011082P00LogDown)) + ((q11EdgeS004G011082P00LogK : Rat) * L2.hi))) = q11EdgeS004G011082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G011082P00LogValue : QI := ⟨((388097644875 : Rat) / 274877906944), ((776195289751 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P00LogValue_exact : logI q11EdgeS004G011082P00LogArgument = q11EdgeS004G011082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P00LogArgument q11EdgeS004G011082P00LogK q11EdgeS004G011082P00LogPositive q11EdgeS004G011082P00LogValue q11EdgeS004G011082P00LogK_exact q11EdgeS004G011082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P00LogArgument = N3.frac (125699470769540899507644467818649903673367281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (125699470769540899507644467818649903673367281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125699470769540899507644467818649903673367280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P00LogPositive.lo = N3.frac (388097644875) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G011082P00LogPositive.hi = N3.frac (776195289751) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G011082P00LogValue.lo = N3.frac (388097644875) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G011082P00LogValue.hi = N3.frac (776195289751) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388097644875 : Int) * 274877906944 = (388097644875 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G011082P00LogPositive.lo = q11EdgeS004G011082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (776195289751 : Int) * 549755813888 = (776195289751 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G011082P00LogPositive.hi = q11EdgeS004G011082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P00AtanMagnitude : Rat := ((3522697536652067623053 : Rat) / 1247882177350000000000)
def q11EdgeS004G011082P00AtanReduced : Rat := ((1247882177350000000000 : Rat) / 3522697536652067623053)
def q11EdgeS004G011082P00AtanRatio : Rat := ((1468831172747932376947 : Rat) / 15338672323958270492212)
def q11EdgeS004G011082P00AtanDown : Rat := ((13161153387 : Rat) / 137438953472)
def q11EdgeS004G011082P00AtanUp : Rat := ((105289227097 : Rat) / 1099511627776)
def q11EdgeS004G011082P00AtanIndex : Nat := 1
theorem q11EdgeS004G011082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P00AtanArgument = q11EdgeS004G011082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P00AtanArgument = N3.frac (3522697536652067623053) (1247882177350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (0 : Int) * 1247882177350000000000 ≤ (3522697536652067623053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3522697536652067623053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P00AtanMagnitude = N3.frac (3522697536652067623053) (1247882177350000000000) := rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3522697536652067623053 : Int) * 1247882177350000000000 = (3522697536652067623053 : Int) * 1247882177350000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P00AtanArgument = q11EdgeS004G011082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P00AtanMagnitude = q11EdgeS004G011082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P00AtanMagnitude = N3.frac (3522697536652067623053) (1247882177350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (1 : Int) * 1247882177350000000000 < (3522697536652067623053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274815359302067623052 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1247882177350000000000 * (3522697536652067623053 : Int) = (1247882177350000000000 : Int) * 1 * (3522697536652067623053 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P00AtanMagnitude) = N3.frac (1247882177350000000000) (3522697536652067623053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P00AtanReduced = N3.frac (1247882177350000000000) (3522697536652067623053) := rfl
  have hInt14 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1247882177350000000000 : Int) * 3522697536652067623053 = (1247882177350000000000 : Int) * 3522697536652067623053 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P00AtanMagnitude) = q11EdgeS004G011082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P00AtanIndex_exact : atIdx q11EdgeS004G011082P00AtanReduced = q11EdgeS004G011082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P00AtanReduced = N3.frac (1247882177350000000000) (3522697536652067623053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3522697536652067623053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3522697536652067623052 rfl
  have hInt12 : (1 : Int) * 3522697536652067623053 ≤ (1247882177350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6460359882147932376947 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3522697536652067623053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3522697536652067623052 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1247882177350000000000 : Int) * 8 < (3 : Int) * 3522697536652067623053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585035191156202869158 rfl
  have hBridge25 : q11EdgeS004G011082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G011082P00AtanIndex]
theorem q11EdgeS004G011082P00AtanRatio_exact : (q11EdgeS004G011082P00AtanReduced - (q11EdgeS004G011082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P00AtanReduced * ((q11EdgeS004G011082P00AtanIndex : Rat) / 4)) = q11EdgeS004G011082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P00AtanReduced = N3.frac (1247882177350000000000) (3522697536652067623053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G011082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G011082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14090790146608270492212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1247882177350000000000 : Int) * 4 - (1 : Int) * 3522697536652067623053) * (14090790146608270492212 : Int) = (1468831172747932376947 : Int) * 3522697536652067623053 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082P00AtanReduced - ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1468831172747932376947) (14090790146608270492212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247882177350000000000 : Int) * (1 : Int) * (3522697536652067623053 : Int) = (311970544337500000000 : Int) * 3522697536652067623053 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082P00AtanReduced * ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (311970544337500000000) (3522697536652067623053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3522697536652067623053 + (311970544337500000000 : Int) * 1) * (3522697536652067623053 : Int) = (3834668080989567623053 : Int) * 1 * 3522697536652067623053 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P00AtanReduced * ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3834668080989567623053) (3522697536652067623053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14090790146608270492212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3522697536652067623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15338672323958270492212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3834668080989567623053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1468831172747932376947 : Int) * 3522697536652067623053 * (15338672323958270492212 : Int) = (1468831172747932376947 : Int) * 14090790146608270492212 * (3834668080989567623053 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P00AtanReduced - ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P00AtanReduced * ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1468831172747932376947) (15338672323958270492212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P00AtanRatio = N3.frac (1468831172747932376947) (15338672323958270492212) := rfl
  have hInt35 : (15338672323958270492212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15338672323958270492212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1468831172747932376947 : Int) * 15338672323958270492212 = (1468831172747932376947 : Int) * 15338672323958270492212 := rfl
  have hBridge38 : ((q11EdgeS004G011082P00AtanReduced - ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P00AtanReduced * ((q11EdgeS004G011082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P00AtanDown_exact : rdn q11EdgeS004G011082P00AtanRatio = q11EdgeS004G011082P00AtanDown := by
  have hBridge1 : q11EdgeS004G011082P00AtanRatio = N3.frac (1468831172747932376947) (15338672323958270492212) := rfl
  have hInt2 : 0 < (15338672323958270492212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105289227096 : Int) * 15338672323958270492212 ≤ (1468831172747932376947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7837755233463819903520 rfl
  have hInt4 : (1468831172747932376947 : Int) * 1099511627776 < ((105289227096 : Int)+1) * 15338672323958270492212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7500917090494450588691 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P00AtanRatio) = N3.frac (105289227096) 1099511627776 := root129_rdn_cert (105289227096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105289227096 : Int) * 137438953472 = (13161153387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P00AtanRatio) = q11EdgeS004G011082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P00AtanUp_exact : rup q11EdgeS004G011082P00AtanRatio = q11EdgeS004G011082P00AtanUp := by
  have hBridge1 : q11EdgeS004G011082P00AtanRatio = N3.frac (1468831172747932376947) (15338672323958270492212) := rfl
  have hInt2 : 0 < (15338672323958270492212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105289227097 : Int)-1) * 15338672323958270492212 < (1468831172747932376947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7837755233463819903519 rfl
  have hInt4 : (1468831172747932376947 : Int) * 1099511627776 ≤ (105289227097 : Int) * 15338672323958270492212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7500917090494450588692 rfl
  have hBridge5 : (rup q11EdgeS004G011082P00AtanRatio) = N3.frac (105289227097) 1099511627776 := root129_rup_cert (105289227097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P00AtanUp = N3.frac (105289227097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105289227097 : Int) * 1099511627776 = (105289227097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P00AtanRatio) = q11EdgeS004G011082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P00AtanH0 : Rat := ((923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G011082P00AtanH1 : Rat := ((48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G011082P00AtanH2 : Rat := ((515603732409495449040487884786742940823772154766810081961229408144933 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G011082P00AtanH3 : Rat := ((3897147771888773295629345749141191400571472855 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G011082P00AtanH4 : Rat := ((206225181619979115256703 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G011082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P00AtanP1 : Rat := ((173215958476141571769 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G011082P00AtanP2 : Rat := ((30003768270808401221896975770653777789361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G011082P00AtanP3 : Rat := ((5197131478924122035554818633460588589330087644182008746149609 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G011082P00AtanP4 : Rat := ((900226110448368958762616934208565753842333056150444164992031386963801756084788321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G011082P00AtanP5 : Rat := ((155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G011082P00AtanP6 : Rat := ((27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G011082P00AtanH6_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 6 0 = q11EdgeS004G011082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P00AtanH5_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 5 1 = q11EdgeS004G011082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-173215958476141571769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH6)) = q11EdgeS004G011082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P00AtanDown ^ 2) 5 0 q11EdgeS004G011082P00AtanH6 q11EdgeS004G011082P00AtanH5 q11EdgeS004G011082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e868c94b3cab8afe : q11EdgeS004G011082P00AtanH4 = N3.frac (206225181619979115256703) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanH4_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 4 2 = q11EdgeS004G011082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH4 = N3.frac (206225181619979115256703) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e868c94b3cab8afe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-173215958476141571769 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-173215958476141571769 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH5) = N3.frac (-173215958476141571769) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-173215958476141571769 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206225181619979115256703 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH5)) = N3.frac (206225181619979115256703) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206225181619979115256703 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206225181619979115256703 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH5)) = q11EdgeS004G011082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P00AtanDown ^ 2) 4 1 q11EdgeS004G011082P00AtanH5 q11EdgeS004G011082P00AtanH4 q11EdgeS004G011082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc3b8f8ff4131bc8 : q11EdgeS004G011082P00AtanH3 = N3.frac (3897147771888773295629345749141191400571472855) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanH3_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 3 3 = q11EdgeS004G011082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH3 = N3.frac (3897147771888773295629345749141191400571472855) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dc3b8f8ff4131bc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P00AtanH4 = N3.frac (206225181619979115256703) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e868c94b3cab8afe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-173215958476141571769 : Int) * (206225181619979115256703 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-3969054721802339611562952406417174925868623 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH4) = N3.frac (-3969054721802339611562952406417174925868623) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-3969054721802339611562952406417174925868623 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3897147771888773295629345749141191400571472855 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH4)) = N3.frac (3897147771888773295629345749141191400571472855) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3897147771888773295629345749141191400571472855 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3897147771888773295629345749141191400571472855 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH4)) = q11EdgeS004G011082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P00AtanDown ^ 2) 3 2 q11EdgeS004G011082P00AtanH4 q11EdgeS004G011082P00AtanH3 q11EdgeS004G011082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f83de035cae5e74c : q11EdgeS004G011082P00AtanH2 = N3.frac (515603732409495449040487884786742940823772154766810081961229408144933) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanH2_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 2 4 = q11EdgeS004G011082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH2 = N3.frac (515603732409495449040487884786742940823772154766810081961229408144933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f83de035cae5e74c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P00AtanH3 = N3.frac (3897147771888773295629345749141191400571472855) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dc3b8f8ff4131bc8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-173215958476141571769 : Int) * (3897147771888773295629345749141191400571472855 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-675048186630873401370431127676989928748575073419187660003017830495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH3) = N3.frac (-675048186630873401370431127676989928748575073419187660003017830495) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-675048186630873401370431127676989928748575073419187660003017830495 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515603732409495449040487884786742940823772154766810081961229408144933 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH3)) = N3.frac (515603732409495449040487884786742940823772154766810081961229408144933) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515603732409495449040487884786742940823772154766810081961229408144933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515603732409495449040487884786742940823772154766810081961229408144933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH3)) = q11EdgeS004G011082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P00AtanDown ^ 2) 2 3 q11EdgeS004G011082P00AtanH3 q11EdgeS004G011082P00AtanH2 q11EdgeS004G011082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d85e02b858fe42ba : q11EdgeS004G011082P00AtanH1 = N3.frac (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanH1_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 1 5 = q11EdgeS004G011082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH1 = N3.frac (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d85e02b858fe42ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P00AtanH2 = N3.frac (515603732409495449040487884786742940823772154766810081961229408144933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f83de035cae5e74c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-173215958476141571769 : Int) * (515603732409495449040487884786742940823772154766810081961229408144933 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-89310794703186774061608338397119648575488970179653504361177748888933056954528009173196477 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH2) = N3.frac (-89310794703186774061608338397119648575488970179653504361177748888933056954528009173196477) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-89310794703186774061608338397119648575488970179653504361177748888933056954528009173196477 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH2)) = N3.frac (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH2)) = q11EdgeS004G011082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P00AtanDown ^ 2) 1 4 q11EdgeS004G011082P00AtanH2 q11EdgeS004G011082P00AtanH1 q11EdgeS004G011082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d782e7887601b8e : q11EdgeS004G011082P00AtanH0 = N3.frac (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanH0_exact : hsum (-q11EdgeS004G011082P00AtanDown ^ 2) 0 6 = q11EdgeS004G011082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge8 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (-173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P00AtanH0 = N3.frac (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3d782e7887601b8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P00AtanH1 = N3.frac (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d85e02b858fe42ba
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-173215958476141571769 : Int) * (48748245796439011128649649362159303054574491312047630517848596315923000854691705465018409929 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2814658039886907558573242747524613113679901887716569446863724850126158435171401021903012793843173244038405231467 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH1) = N3.frac (-2814658039886907558573242747524613113679901887716569446863724850126158435171401021903012793843173244038405231467) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2814658039886907558573242747524613113679901887716569446863724850126158435171401021903012793843173244038405231467 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH1)) = N3.frac (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P00AtanDown ^ 2)) * q11EdgeS004G011082P00AtanH1)) = q11EdgeS004G011082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P00AtanDown ^ 2) 0 5 q11EdgeS004G011082P00AtanH1 q11EdgeS004G011082P00AtanH0 q11EdgeS004G011082P00AtanH1_exact hBridge33
theorem q11EdgeS004G011082P00AtanP0_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04640de16932a3bd : q11EdgeS004G011082P00AtanP1 = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanP1_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP1 = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_04640de16932a3bd
  have hBridge2 : q11EdgeS004G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge10 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (173215958476141571769 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00AtanP0 * (q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173215958476141571769 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (173215958476141571769 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P00AtanP0 * (q11EdgeS004G011082P00AtanDown ^ 2)) = q11EdgeS004G011082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00AtanDown ^ 2) 0 q11EdgeS004G011082P00AtanP0 q11EdgeS004G011082P00AtanP1 q11EdgeS004G011082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_024695b11ce8fe3c : q11EdgeS004G011082P00AtanP2 = N3.frac (30003768270808401221896975770653777789361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanP2_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP2 = N3.frac (30003768270808401221896975770653777789361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_024695b11ce8fe3c
  have hBridge2 : q11EdgeS004G011082P00AtanP1 = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_04640de16932a3bd
  have hBridge3 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge10 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173215958476141571769 : Int) * (173215958476141571769 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (30003768270808401221896975770653777789361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00AtanP1 * (q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (30003768270808401221896975770653777789361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30003768270808401221896975770653777789361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (30003768270808401221896975770653777789361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P00AtanP1 * (q11EdgeS004G011082P00AtanDown ^ 2)) = q11EdgeS004G011082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00AtanDown ^ 2) 1 q11EdgeS004G011082P00AtanP1 q11EdgeS004G011082P00AtanP2 q11EdgeS004G011082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bbdbc8ab1ad23036 : q11EdgeS004G011082P00AtanP3 = N3.frac (5197131478924122035554818633460588589330087644182008746149609) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanP3_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP3 = N3.frac (5197131478924122035554818633460588589330087644182008746149609) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bbdbc8ab1ad23036
  have hBridge2 : q11EdgeS004G011082P00AtanP2 = N3.frac (30003768270808401221896975770653777789361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_024695b11ce8fe3c
  have hBridge3 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge10 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30003768270808401221896975770653777789361 : Int) * (173215958476141571769 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5197131478924122035554818633460588589330087644182008746149609 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00AtanP2 * (q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (5197131478924122035554818633460588589330087644182008746149609) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5197131478924122035554818633460588589330087644182008746149609 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5197131478924122035554818633460588589330087644182008746149609 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P00AtanP2 * (q11EdgeS004G011082P00AtanDown ^ 2)) = q11EdgeS004G011082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00AtanDown ^ 2) 2 q11EdgeS004G011082P00AtanP2 q11EdgeS004G011082P00AtanP3 q11EdgeS004G011082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f41a313ce2cc2dcb : q11EdgeS004G011082P00AtanP4 = N3.frac (900226110448368958762616934208565753842333056150444164992031386963801756084788321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanP4_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP4 = N3.frac (900226110448368958762616934208565753842333056150444164992031386963801756084788321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f41a313ce2cc2dcb
  have hBridge2 : q11EdgeS004G011082P00AtanP3 = N3.frac (5197131478924122035554818633460588589330087644182008746149609) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bbdbc8ab1ad23036
  have hBridge3 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge10 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5197131478924122035554818633460588589330087644182008746149609 : Int) * (173215958476141571769 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (900226110448368958762616934208565753842333056150444164992031386963801756084788321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00AtanP3 * (q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (900226110448368958762616934208565753842333056150444164992031386963801756084788321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (900226110448368958762616934208565753842333056150444164992031386963801756084788321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (900226110448368958762616934208565753842333056150444164992031386963801756084788321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P00AtanP3 * (q11EdgeS004G011082P00AtanDown ^ 2)) = q11EdgeS004G011082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00AtanDown ^ 2) 3 q11EdgeS004G011082P00AtanP3 q11EdgeS004G011082P00AtanP4 q11EdgeS004G011082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bdb0d0e2520507af : q11EdgeS004G011082P00AtanP5 = N3.frac (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanP5_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP5 = N3.frac (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bdb0d0e2520507af
  have hBridge2 : q11EdgeS004G011082P00AtanP4 = N3.frac (900226110448368958762616934208565753842333056150444164992031386963801756084788321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f41a313ce2cc2dcb
  have hBridge3 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge10 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (900226110448368958762616934208565753842333056150444164992031386963801756084788321 : Int) * (173215958476141571769 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00AtanP4 * (q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P00AtanP4 * (q11EdgeS004G011082P00AtanDown ^ 2)) = q11EdgeS004G011082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00AtanDown ^ 2) 4 q11EdgeS004G011082P00AtanP4 q11EdgeS004G011082P00AtanP5 q11EdgeS004G011082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0149e3a28720d624 : q11EdgeS004G011082P00AtanP6 = N3.frac (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanP6_exact : (q11EdgeS004G011082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P00AtanP6 = N3.frac (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0149e3a28720d624
  have hBridge2 : q11EdgeS004G011082P00AtanP5 = N3.frac (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bdb0d0e2520507af
  have hBridge3 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13161153387 : Int) * (13161153387 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (173215958476141571769 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P00AtanDown ^ 2) = (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanDown) := pow_two q11EdgeS004G011082P00AtanDown
  have hBridge10 : (q11EdgeS004G011082P00AtanDown ^ 2) = N3.frac (173215958476141571769) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155933528566563113905908976193622061271514463373841790530062596305784222451434563099159988792594509849 : Int) * (173215958476141571769 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P00AtanP5 * (q11EdgeS004G011082P00AtanDown ^ 2)) = N3.frac (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P00AtanP5 * (q11EdgeS004G011082P00AtanDown ^ 2)) = q11EdgeS004G011082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P00AtanDown ^ 2) 5 q11EdgeS004G011082P00AtanP5 q11EdgeS004G011082P00AtanP6 q11EdgeS004G011082P00AtanP5_exact hBridge19
def q11EdgeS004G011082P00AtanSeries : QI := ⟨((2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397 : Rat) / (5005 * 2 ^ 481)), ((2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G011082P00AtanShifted : QI := ⟨((1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997 : Rat) / (477313995361328125 * 2 ^ 481)), ((1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G011082P00AtanPositive : QI := ⟨((3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781 : Rat) / (477313995361328125 * 2 ^ 481)), ((3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G011082P00AtanValue : QI := ⟨((169097848057 : Rat) / 137438953472), ((676391392229 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_87bed7664f550fd3 : q11EdgeS004G011082P00AtanSeries.lo = N3.frac (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89ef5544e637549c : q11EdgeS004G011082P00AtanSeries.hi = N3.frac (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanSeries_exact : atser q11EdgeS004G011082P00AtanRatio = q11EdgeS004G011082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P00AtanRatio q11EdgeS004G011082P00AtanDown q11EdgeS004G011082P00AtanUp q11EdgeS004G011082P00AtanH0 q11EdgeS004G011082P00AtanP6 q11EdgeS004G011082P00AtanSeries
    q11EdgeS004G011082P00AtanDown_exact q11EdgeS004G011082P00AtanUp_exact q11EdgeS004G011082P00AtanH0_exact q11EdgeS004G011082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P00AtanDown = N3.frac (13161153387) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G011082P00AtanUp = N3.frac (105289227097) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P00AtanH0 = N3.frac (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3d782e7887601b8e
  have hBridge7 : q11EdgeS004G011082P00AtanP6 = N3.frac (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0149e3a28720d624
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (13161153387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13161153387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13161153387 : Int) * (923074769792869104204575587730703616558909186193899456380778667766731927626011831729225680329368040239271639706773 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (12148728632913664499249705937359465546967436920901253469083343924975471635196124488465172629554241458364642231339839155790151 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanH0) = N3.frac (12148728632913664499249705937359465546967436920901253469083343924975471635196124488465172629554241458364642231339839155790151) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13161153387 : Int) * (27010175609224031925844767765675919534556887011128437144937733201994939284203378945720037596864366196337344808983010852881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) = N3.frac (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) / (13 : Rat)) = N3.frac (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12148728632913664499249705937359465546967436920901253469083343924975471635196124488465172629554241458364642231339839155790151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanH0) - ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) / (13 : Rat))) = N3.frac (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12148728632913664499249705937359465546967436920901253469083343924975471635196124488465172629554241458364642231339839155790151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (355485064202803656222627998115454050726572837030689337222113857235538050317152656408307761971738793744533552627333621311852531857947 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2983278943088750118585780324222227645650908019655788693183087642161352779546231976672916152233956641013066224840741360165774235400222220535374930587 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanH0) + ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) / (13 : Rat))) = N3.frac (2983278943088750118585780324222227645650908019655788693183087642161352779546231976672916152233956641013066224840741360165774235400222220535374930587) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((105289227097 : Int) * 137438953472 - (13161153387 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G011082P00AtanUp - q11EdgeS004G011082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2983278943088750118585780324222227645650908019655788693183087642161352779546231976672916152233956641013066224840741360165774235400222220535374930587 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanH0) + ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P00AtanUp - q11EdgeS004G011082P00AtanDown)) = N3.frac (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082P00AtanSeries.lo = N3.frac (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87bed7664f550fd3
  have hBridge52 : q11EdgeS004G011082P00AtanSeries.hi = N3.frac (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89ef5544e637549c
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanH0) - ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) / (13 : Rat))) = q11EdgeS004G011082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanH0) + ((q11EdgeS004G011082P00AtanDown * q11EdgeS004G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P00AtanUp - q11EdgeS004G011082P00AtanDown)) = q11EdgeS004G011082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d310a5c41bd79eb3 : q11EdgeS004G011082P00AtanShifted.lo = N3.frac (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04cbb856f3739451 : q11EdgeS004G011082P00AtanShifted.hi = N3.frac (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanShifted_exact : atanS q11EdgeS004G011082P00AtanReduced = q11EdgeS004G011082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P00AtanReduced q11EdgeS004G011082P00AtanRatio q11EdgeS004G011082P00AtanIndex q11EdgeS004G011082P00AtanSeries q11EdgeS004G011082P00AtanShifted
    q11EdgeS004G011082P00AtanIndex_exact q11EdgeS004G011082P00AtanRatio_exact q11EdgeS004G011082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P00AtanSeries.lo = N3.frac (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87bed7664f550fd3
  have hBridge9 : q11EdgeS004G011082P00AtanSeries.hi = N3.frac (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89ef5544e637549c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2983278943088476395086344165406936222092359120036729232098574011371691751876160612374171944688522244036347985969558069330251188511812094085844311397 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G011082P00AtanSeries.lo) = N3.frac (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2983278943117170648391245265528472689857778821956100997950587852252828236162631192587037688220265908269491120509738363452019252748326444606868808347 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G011082P00AtanSeries.hi) = N3.frac (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P00AtanShifted.lo = N3.frac (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d310a5c41bd79eb3
  have hBridge21 : q11EdgeS004G011082P00AtanShifted.hi = N3.frac (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04cbb856f3739451
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G011082P00AtanSeries.lo) = q11EdgeS004G011082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G011082P00AtanSeries.hi) = q11EdgeS004G011082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_769579135934e1bf : q11EdgeS004G011082P00AtanPositive.lo = N3.frac (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_021140358bab117c : q11EdgeS004G011082P00AtanPositive.hi = N3.frac (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P00AtanPositive_exact : atanP q11EdgeS004G011082P00AtanMagnitude = q11EdgeS004G011082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P00AtanMagnitude q11EdgeS004G011082P00AtanReduced q11EdgeS004G011082P00AtanShifted q11EdgeS004G011082P00AtanPositive
    q11EdgeS004G011082P00AtanReduced_exact q11EdgeS004G011082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P00AtanMagnitude = N3.frac (3522697536652067623053) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (1 : Int) * 1247882177350000000000 < (3522697536652067623053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274815359302067623052 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P00AtanShifted.lo = N3.frac (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d310a5c41bd79eb3
  have hBridge24 : q11EdgeS004G011082P00AtanShifted.hi = N3.frac (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04cbb856f3739451
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1014570658276395508360734837473755992862392442700890184963466427167794896131927854574185939050156602494364872959669221512754996398869244582322212210766017612214699 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P00AtanShifted.hi) = N3.frac (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1014570658273659011114240686730379963634403314734979182299558348430794506391301433356785799647489044592224097019392941740531733669456697364820441674047710930406997 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P00AtanShifted.lo) = N3.frac (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P00AtanPositive.lo = N3.frac (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_769579135934e1bf
  have hBridge46 : q11EdgeS004G011082P00AtanPositive.hi = N3.frac (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_021140358bab117c
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P00AtanShifted.hi) = q11EdgeS004G011082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P00AtanShifted.lo) = q11EdgeS004G011082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P00AtanValue_exact : atanI q11EdgeS004G011082P00AtanArgument = q11EdgeS004G011082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P00AtanArgument q11EdgeS004G011082P00AtanMagnitude q11EdgeS004G011082P00AtanPositive q11EdgeS004G011082P00AtanValue
    q11EdgeS004G011082P00AtanMagnitude_exact q11EdgeS004G011082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P00AtanArgument = N3.frac (3522697536652067623053) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (0 : Int) * 1247882177350000000000 ≤ (3522697536652067623053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3522697536652067623053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P00AtanPositive.lo = N3.frac (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_769579135934e1bf
  have hBridge10 : q11EdgeS004G011082P00AtanPositive.hi = N3.frac (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_021140358bab117c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1352782784456 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1759229264241865013096313710964646651577828369249017382292236607987859835799860729859407908541649988857802270841607097318904745300466797079839526325380391481901056 rfl
  have hInt13 : (3666572899433935224877410700956036394050896610945211747841003715469735174418294034731589372580615460328440604116546740333869291113365814183329192920650617021533781 : Int) * 1099511627776 < ((1352782784456 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1220879281887655616417406636461729187707399159139612647395660231711882586836729641978614713725649151243617900946158433761668740698609639527136473674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P00AtanPositive.lo) = N3.frac (1352782784456) 1099511627776 := root129_rdn_cert (1352782784456 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1352782784458 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1787931276392989969214881769079963953944304975446524690805951762914557541141470858383104339034653930044401737112811534406871838056353968474202475450053384300658687 rfl
  have hInt17 : (3666572899436671722138805394430060026426454340648254629701337931848678714307359940147488224096465970089771493168159515806599654701717189056233830887364305886376363 : Int) * 1099511627776 ≤ (1352782784458 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1192177269736530660298838578346411885340922552942105338881945076785184881495119513454918283232645210057018434674953996673701647942722468132773524549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS004G011082P00AtanPositive.hi) = N3.frac (1352782784458) 1099511627776 := root129_rup_cert (1352782784458 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P00AtanValue.lo = N3.frac (169097848057) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G011082P00AtanValue.hi = N3.frac (676391392229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1352782784456 : Int) * 137438953472 = (169097848057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P00AtanPositive.lo) = q11EdgeS004G011082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1352782784458 : Int) * 549755813888 = (676391392229 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P00AtanPositive.hi) = q11EdgeS004G011082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P00 : EV := ⟨⟨((297678780841 : Rat) / 1099511627776), ((297678780845 : Rat) / 1099511627776)⟩, ⟨((388097644875 : Rat) / 549755813888), ((776195289751 : Rat) / 1099511627776)⟩, ⟨((169097848057 : Rat) / 137438953472), ((676391392229 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G011082P00AtU_exact : edge q11EdgeS004G011082P00U q11EdgeS004G011082Y = q11EdgeS004G011082P00 := by
  refine q11Edge082_exact q11EdgeS004G011082P00U q11EdgeS004G011082Y q11EdgeS004G011082P00LogArgument q11EdgeS004G011082P00AtanArgument q11EdgeS004G011082P00LogValue q11EdgeS004G011082P00AtanValue q11EdgeS004G011082P00
    q11EdgeS004G011082P00LogArgument_exact q11EdgeS004G011082P00AtanArgument_exact q11EdgeS004G011082P00LogValue_exact q11EdgeS004G011082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P00U = N3.frac (10568092609956202869159) (5534501224497244205000) := rfl
  have hBridge5 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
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
  have hInt17 : 0 < (5534501224497244205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5534501224497244204999 rfl
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (10568092609956202869159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10568092609956202869159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P00LogValue.lo = N3.frac (388097644875) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G011082P00LogValue.hi = N3.frac (776195289751) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (388097644875 : Int) * (549755813888 : Int) = (388097644875 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) = N3.frac (388097644875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (776195289751 : Int) * (1099511627776 : Int) = (776195289751 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) = N3.frac (776195289751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P00AtanValue.lo = N3.frac (169097848057) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G011082P00AtanValue.hi = N3.frac (676391392229) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((388097644875 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161658169013 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) - (1 : Rat)) = N3.frac (-161658169013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10568092609956202869159 : Int) * (-161658169013 : Int) * (3042624225137615091532866519040000 : Int) = (-1708418501285336129950221147170067 : Int) * 5534501224497244205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1708418501285336129950221147170067) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1188525087944380895130025984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (169097848057 : Int) * (1188525087944380895130025984 : Int) = (989129019462040438635703125 : Int) * 1106900244899448841 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.lo) = N3.frac (989129019462040438635703125) (1188525087944380895130025984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1188525087944380895130025984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1708418501285336129950221147170067 : Int) * 1188525087944380895130025984 + (989129019462040438635703125 : Int) * 3042624225137615091532866519040000) * (3042624225137615091532866519040000 : Int) = (823751788537487392957178852829933 : Int) * 3042624225137615091532866519040000 * 1188525087944380895130025984 := rfl
  have hBridge57 : ((q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.lo)) = N3.frac (823751788537487392957178852829933) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((776195289751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323316338025 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) - (1 : Rat)) = N3.frac (-323316338025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (243409938011009207322629321523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10568092609956202869159 : Int) * (-323316338025 : Int) * (243409938011009207322629321523200 : Int) = (-136673480102404166691619443658839 : Int) * 5534501224497244205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) - (1 : Rat))) = N3.frac (-136673480102404166691619443658839) (243409938011009207322629321523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (676391392229 : Int) * (4754100351777523580520103936 : Int) = (3956516077854011202249140625 : Int) * 1106900244899448841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.hi) = N3.frac (3956516077854011202249140625) (4754100351777523580520103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (243409938011009207322629321523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (243409938011009207322629321523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-136673480102404166691619443658839 : Int) * 4754100351777523580520103936 + (3956516077854011202249140625 : Int) * 243409938011009207322629321523200) * (243409938011009207322629321523200 : Int) = (65900143083721206863536556341161 : Int) * 243409938011009207322629321523200 * 4754100351777523580520103936 := rfl
  have hBridge77 : ((q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.hi)) = N3.frac (65900143083721206863536556341161) (243409938011009207322629321523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3042624225137615091532866519040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (297678780841 : Int) * 3042624225137615091532866519040000 ≤ (823751788537487392957178852829933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1986535929599951469989263214379008 rfl
  have hInt80 : (823751788537487392957178852829933 : Int) * 1099511627776 < ((297678780841 : Int)+1) * 3042624225137615091532866519040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056088295537663621543603304660991 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.lo))) = N3.frac (297678780841) 1099511627776 := root129_rdn_cert (297678780841 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (243409938011009207322629321523200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((297678780845 : Int)-1) * 243409938011009207322629321523200 < (65900143083721206863536556341161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222777320039168759198400838107135 rfl
  have hInt84 : (65900143083721206863536556341161 : Int) * 1099511627776 ≤ (297678780845 : Int) * 243409938011009207322629321523200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20632617971840448124228483416064 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.hi))) = N3.frac (297678780845) 1099511627776 := root129_rup_cert (297678780845 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P00.g.lo = N3.frac (297678780841) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (297678780841 : Int) * 1099511627776 = (297678780841 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.lo))) = q11EdgeS004G011082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P00.g.hi = N3.frac (297678780845) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (297678780845 : Int) * 1099511627776 = (297678780845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P00AtanValue.hi))) = q11EdgeS004G011082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P00.l.lo = N3.frac (388097644875) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388097644875 : Int) * 549755813888 = (388097644875 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.lo) = q11EdgeS004G011082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P00.l.hi = N3.frac (776195289751) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (776195289751 : Int) * 1099511627776 = (776195289751 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P00LogValue.hi) = q11EdgeS004G011082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P00.a.lo = N3.frac (169097848057) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (169097848057 : Int) * 137438953472 = (169097848057 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G011082P00AtanValue.lo = q11EdgeS004G011082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P00.a.hi = N3.frac (676391392229) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (676391392229 : Int) * 549755813888 = (676391392229 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G011082P00AtanValue.hi = q11EdgeS004G011082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P00_exact : edge (q11EdgeS004G011082X - pinnedEdge 0) q11EdgeS004G011082Y = q11EdgeS004G011082P00 := by
  rw [q11EdgeS004G011082P00U_exact]
  exact q11EdgeS004G011082P00AtU_exact

end Li2Lean.P0.Q11Data
end
