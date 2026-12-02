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
def q11EdgeS004G011082F03U : Rat := ((31322472201820868637909 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082F03LogArgument : Rat := ((995112154190771046262031099856120576951892281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082F03AtanArgument : Rat := ((10440824067273622879303 : Rat) / 1247882177350000000000)
theorem q11EdgeS004G011082F03U_exact : q11EdgeS004G011082X + frequencyEdge 3 = q11EdgeS004G011082F03U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 2 + (7 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (31322472201820868637909 : Int) * 5534501224497244205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G011082X + frequencyEdge 3) = N3.frac (31322472201820868637909) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082F03U = N3.frac (31322472201820868637909) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31322472201820868637909 : Int) * 5534501224497244205000 = (31322472201820868637909 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X + frequencyEdge 3) = q11EdgeS004G011082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082F03LogArgument_exact : q11EdgeS004G011082F03U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082F03LogArgument := by
  have hBridge1 : q11EdgeS004G011082F03U = N3.frac (31322472201820868637909) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31322472201820868637909 : Int) * (31322472201820868637909 : Int) * (30630703803961495498646065639406082025000000 : Int) = (981097264833841054584828599856120576951892281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082F03U * q11EdgeS004G011082F03U) = N3.frac (981097264833841054584828599856120576951892281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03U ^ 2) = (q11EdgeS004G011082F03U * q11EdgeS004G011082F03U) := pow_two q11EdgeS004G011082F03U
  have hBridge8 : (q11EdgeS004G011082F03U ^ 2) = N3.frac (981097264833841054584828599856120576951892281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((981097264833841054584828599856120576951892281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (995112154190771046262031099856120576951892281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082F03U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (995112154190771046262031099856120576951892281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082F03LogArgument = N3.frac (995112154190771046262031099856120576951892281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (995112154190771046262031099856120576951892281 : Int) * 30630703803961495498646065639406082025000000 = (995112154190771046262031099856120576951892281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082F03U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082F03AtanArgument_exact : q11EdgeS004G011082F03U / q11EdgeS004G011082Y = q11EdgeS004G011082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G011082F03U = N3.frac (31322472201820868637909) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31322472201820868637909 : Int) * 1106900244899448841 * (1247882177350000000000 : Int) = (10440824067273622879303 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082F03U / q11EdgeS004G011082Y) = N3.frac (10440824067273622879303) (1247882177350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082F03AtanArgument = N3.frac (10440824067273622879303) (1247882177350000000000) := rfl
  have hInt10 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10440824067273622879303 : Int) * 1247882177350000000000 = (10440824067273622879303 : Int) * 1247882177350000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082F03U / q11EdgeS004G011082Y) = q11EdgeS004G011082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082F03LogK : Int := 5
def q11EdgeS004G011082F03LogDown : Rat := ((558129409687 : Rat) / 549755813888)
def q11EdgeS004G011082F03LogUp : Rat := ((1116258819375 : Rat) / 1099511627776)
def q11EdgeS004G011082F03LogY : Rat := ((8373595799 : Rat) / 1107885223575)
theorem q11EdgeS004G011082F03LogK_exact : logRed q11EdgeS004G011082F03LogArgument = q11EdgeS004G011082F03LogK := by
  have hBridge1 : q11EdgeS004G011082F03LogArgument = N3.frac (995112154190771046262031099856120576951892281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5481549514606430451415168019027267553885879 : Int) * 995112154190771046262031099856120576951892281 + (178081332400789041226630845847757848208168071 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082F03LogArgument.num = (995112154190771046262031099856120576951892281 : Int) ∧ q11EdgeS004G011082F03LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (-5481549514606430451415168019027267553885879) (178081332400789041226630845847757848208168071) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 995112154190771046262031099856120576951892281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (995112154190771046262031099856120576951892281 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 995112154190771046262031099856120576951892281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (980182521726767855956674100460994624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (995112154190771046262031099856120576951892281 : Int) * 1 * (980182521726767855956674100460994624800000000 : Int) = (995112154190771046262031099856120576951892281 : Int) * 30630703803961495498646065639406082025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082F03LogArgument / pow2z (5 : Int)) = N3.frac (995112154190771046262031099856120576951892281) (980182521726767855956674100460994624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (980182521726767855956674100460994624800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980182521726767855956674100460994624799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (995112154190771046262031099856120576951892281 : Int) * 3 ≤ (4 : Int) * 980182521726767855956674100460994624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 935393624334758285040603102275616768344323157 rfl
  have hBridge42 : (q11EdgeS004G011082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (980182521726767855956674100460994624800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980182521726767855956674100460994624799999999 rfl
  have hInt45 : (2 : Int) * 980182521726767855956674100460994624800000000 ≤ (995112154190771046262031099856120576951892281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024971419118777426872745098646372481255676843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G011082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 995112154190771046262031099856120576951892281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G011082F03LogDown_exact : rdn (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK) = q11EdgeS004G011082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogArgument = N3.frac (995112154190771046262031099856120576951892281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980182521726767855956674100460994624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (995112154190771046262031099856120576951892281 : Int) * 1 * (980182521726767855956674100460994624800000000 : Int) = (995112154190771046262031099856120576951892281 : Int) * 30630703803961495498646065639406082025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK) = N3.frac (995112154190771046262031099856120576951892281) (980182521726767855956674100460994624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (980182521726767855956674100460994624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1116258819374 : Int) * 980182521726767855956674100460994624800000000 ≤ (995112154190771046262031099856120576951892281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224582408926090150465405943895249450519597056 rfl
  have hInt18 : (995112154190771046262031099856120576951892281 : Int) * 1099511627776 < ((1116258819374 : Int)+1) * 980182521726767855956674100460994624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755600112800677705491268156565745174280402943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK)) = N3.frac (1116258819374) 1099511627776 := root129_rdn_cert (1116258819374 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F03LogDown = N3.frac (558129409687) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116258819374 : Int) * 549755813888 = (558129409687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK)) = q11EdgeS004G011082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F03LogUp_exact : rup (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK) = q11EdgeS004G011082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogArgument = N3.frac (995112154190771046262031099856120576951892281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980182521726767855956674100460994624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (995112154190771046262031099856120576951892281 : Int) * 1 * (980182521726767855956674100460994624800000000 : Int) = (995112154190771046262031099856120576951892281 : Int) * 30630703803961495498646065639406082025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK) = N3.frac (995112154190771046262031099856120576951892281) (980182521726767855956674100460994624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (980182521726767855956674100460994624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1116258819375 : Int)-1) * 980182521726767855956674100460994624800000000 < (995112154190771046262031099856120576951892281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224582408926090150465405943895249450519597055 rfl
  have hInt18 : (995112154190771046262031099856120576951892281 : Int) * 1099511627776 ≤ (1116258819375 : Int) * 980182521726767855956674100460994624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 755600112800677705491268156565745174280402944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK)) = N3.frac (1116258819375) 1099511627776 := root129_rup_cert (1116258819375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F03LogUp = N3.frac (1116258819375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116258819375 : Int) * 1099511627776 = (1116258819375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082F03LogArgument / pow2z q11EdgeS004G011082F03LogK)) = q11EdgeS004G011082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F03LogY_exact : logCoordinate q11EdgeS004G011082F03LogDown = q11EdgeS004G011082F03LogY := by
  have hBridge1 : q11EdgeS004G011082F03LogDown = N3.frac (558129409687) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((558129409687 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (8373595799 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082F03LogDown - (1 : Rat)) = N3.frac (8373595799) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((558129409687 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1107885223575 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082F03LogDown + (1 : Rat)) = N3.frac (1107885223575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8373595799 : Int) * 549755813888 * (1107885223575 : Int) = (8373595799 : Int) * 549755813888 * (1107885223575 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082F03LogDown - (1 : Rat)) / (q11EdgeS004G011082F03LogDown + (1 : Rat))) = N3.frac (8373595799) (1107885223575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082F03LogDown = ((q11EdgeS004G011082F03LogDown - (1 : Rat)) / (q11EdgeS004G011082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082F03LogDown = N3.frac (8373595799) (1107885223575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt23 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8373595799 : Int) * 1107885223575 = (8373595799 : Int) * 1107885223575 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082F03LogDown = q11EdgeS004G011082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082F03LogH0 : Rat := ((214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132 : Rat) / 214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125)
def q11EdgeS004G011082F03LogH1 : Rat := ((58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207 : Rat) / 174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125)
def q11EdgeS004G011082F03LogH2 : Rat := ((28477841097627035698099090597125518793096207863281992780493975185901112032 : Rat) / 142383395368795902949528072888526866130749744234751944731802937542236328125)
def q11EdgeS004G011082F03LogH3 : Rat := ((16572615786911841922615235070438322554238008867607 : Rat) / 116003156085094436452033825032770228319615655078125)
def q11EdgeS004G011082F03LogH4 : Rat := ((1500237489859283374180276 : Rat) / 13501506354774105093586875)
def q11EdgeS004G011082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F03LogP1 : Rat := ((70117106605030448401 : Rat) / 1227409668615827735780625)
def q11EdgeS004G011082F03LogP2 : Rat := ((4916408638661204533582738504315123456801 : Rat) / 1506534494611616057818621104321691276878125390625)
def q11EdgeS004G011082F03LogP3 : Rat := ((344724348630900299540639998753683309122909356379982183025201 : Rat) / 1849135004789557181162702245305543715983762912139635645867570617431640625)
def q11EdgeS004G011082F03LogP4 : Rat := ((24171073902302518405219064775850513244658896038670328917548349524434211713153601 : Rat) / 2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625)
def q11EdgeS004G011082F03LogP5 : Rat := ((1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001 : Rat) / 2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625)
def q11EdgeS004G011082F03LogP6 : Rat := ((118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401 : Rat) / 3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625)
theorem q11EdgeS004G011082F03LogH6_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 6 0 = q11EdgeS004G011082F03LogH6 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082F03LogH5_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 5 1 = q11EdgeS004G011082F03LogH5 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70117106605030448401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1227409668615827735780625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH6)) = q11EdgeS004G011082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 5 0 q11EdgeS004G011082F03LogH6 q11EdgeS004G011082F03LogH5 q11EdgeS004G011082F03LogH6_exact hBridge32
theorem q11EdgeS004G011082F03LogH4_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 4 2 = q11EdgeS004G011082F03LogH4 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH4 = N3.frac (1500237489859283374180276) (13501506354774105093586875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13501506354774105093586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70117106605030448401 : Int) * (1 : Int) * (13501506354774105093586875 : Int) = (70117106605030448401 : Int) * 1227409668615827735780625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH5) = N3.frac (70117106605030448401) (13501506354774105093586875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13501506354774105093586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13501506354774105093586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13501506354774105093586875 + (70117106605030448401 : Int) * 9) * (13501506354774105093586875 : Int) = (1500237489859283374180276 : Int) * 9 * 13501506354774105093586875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH5)) = N3.frac (1500237489859283374180276) (13501506354774105093586875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13501506354774105093586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13501506354774105093586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1500237489859283374180276 : Int) * 13501506354774105093586875 = (1500237489859283374180276 : Int) * 13501506354774105093586875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH5)) = q11EdgeS004G011082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 4 1 q11EdgeS004G011082F03LogH5 q11EdgeS004G011082F03LogH4 q11EdgeS004G011082F03LogH5_exact hBridge32
theorem q11EdgeS004G011082F03LogH3_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 3 3 = q11EdgeS004G011082F03LogH3 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH3 = N3.frac (16572615786911841922615235070438322554238008867607) (116003156085094436452033825032770228319615655078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F03LogH4 = N3.frac (1500237489859283374180276) (13501506354774105093586875) := rfl
  have hInt19 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13501506354774105093586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16571879440727776636004832147538604045659379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70117106605030448401 : Int) * (1500237489859283374180276 : Int) * (16571879440727776636004832147538604045659379296875 : Int) = (105192312009326658628988985674072654089938676 : Int) * 1227409668615827735780625 * 13501506354774105093586875 := rfl
  have hBridge23 : ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH4) = N3.frac (105192312009326658628988985674072654089938676) (16571879440727776636004832147538604045659379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16571879440727776636004832147538604045659379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116003156085094436452033825032770228319615655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16571879440727776636004832147538604045659379296875 + (105192312009326658628988985674072654089938676 : Int) * 7) * (116003156085094436452033825032770228319615655078125 : Int) = (16572615786911841922615235070438322554238008867607 : Int) * 7 * 16571879440727776636004832147538604045659379296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH4)) = N3.frac (16572615786911841922615235070438322554238008867607) (116003156085094436452033825032770228319615655078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116003156085094436452033825032770228319615655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116003156085094436452033825032770228319615655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16572615786911841922615235070438322554238008867607 : Int) * 116003156085094436452033825032770228319615655078125 = (16572615786911841922615235070438322554238008867607 : Int) * 116003156085094436452033825032770228319615655078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH4)) = q11EdgeS004G011082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 3 2 q11EdgeS004G011082F03LogH4 q11EdgeS004G011082F03LogH3 q11EdgeS004G011082F03LogH4_exact hBridge32
theorem q11EdgeS004G011082F03LogH2_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 2 4 = q11EdgeS004G011082F03LogH2 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH2 = N3.frac (28477841097627035698099090597125518793096207863281992780493975185901112032) (142383395368795902949528072888526866130749744234751944731802937542236328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F03LogH3 = N3.frac (16572615786911841922615235070438322554238008867607) (116003156085094436452033825032770228319615655078125) := rfl
  have hInt19 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116003156085094436452033825032770228319615655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70117106605030448401 : Int) * (16572615786911841922615235070438322554238008867607 : Int) * (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) = (1162023867855108193476019420145566946259016331603834133387677453846407 : Int) * 1227409668615827735780625 * 116003156085094436452033825032770228319615655078125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH3) = N3.frac (1162023867855108193476019420145566946259016331603834133387677453846407) (142383395368795902949528072888526866130749744234751944731802937542236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142383395368795902949528072888526866130749744234751944731802937542236328125 + (1162023867855108193476019420145566946259016331603834133387677453846407 : Int) * 5) * (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) = (28477841097627035698099090597125518793096207863281992780493975185901112032 : Int) * 5 * 142383395368795902949528072888526866130749744234751944731802937542236328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH3)) = N3.frac (28477841097627035698099090597125518793096207863281992780493975185901112032) (142383395368795902949528072888526866130749744234751944731802937542236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28477841097627035698099090597125518793096207863281992780493975185901112032 : Int) * 142383395368795902949528072888526866130749744234751944731802937542236328125 = (28477841097627035698099090597125518793096207863281992780493975185901112032 : Int) * 142383395368795902949528072888526866130749744234751944731802937542236328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH3)) = q11EdgeS004G011082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 2 3 q11EdgeS004G011082F03LogH3 q11EdgeS004G011082F03LogH2 q11EdgeS004G011082F03LogH3_exact hBridge32
theorem q11EdgeS004G011082F03LogH1_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 1 5 = q11EdgeS004G011082F03LogH1 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH1 = N3.frac (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207) (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F03LogH2 = N3.frac (28477841097627035698099090597125518793096207863281992780493975185901112032) (142383395368795902949528072888526866130749744234751944731802937542236328125) := rfl
  have hInt19 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142383395368795902949528072888526866130749744234751944731802937542236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70117106605030448401 : Int) * (28477841097627035698099090597125518793096207863281992780493975185901112032 : Int) * (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) = (1996783820123432179299109359383580143829694352014527982335336985962312550870336537965496260832 : Int) * 1227409668615827735780625 * 142383395368795902949528072888526866130749744234751944731802937542236328125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH2) = N3.frac (1996783820123432179299109359383580143829694352014527982335336985962312550870336537965496260832) (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 + (1996783820123432179299109359383580143829694352014527982335336985962312550870336537965496260832 : Int) * 3) * (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) = (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207 : Int) * 3 * 174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH2)) = N3.frac (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207) (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207 : Int) * 174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 = (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207 : Int) * 174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH2)) = q11EdgeS004G011082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 1 4 q11EdgeS004G011082F03LogH2 q11EdgeS004G011082F03LogH1 q11EdgeS004G011082F03LogH2_exact hBridge32
theorem q11EdgeS004G011082F03LogH0_exact : hsum (q11EdgeS004G011082F03LogY ^ 2) 0 6 = q11EdgeS004G011082F03LogH0 := by
  have hBridge1 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt2 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge6 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge8 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F03LogH0 = N3.frac (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132) (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F03LogH1 = N3.frac (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207) (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125) := rfl
  have hInt19 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70117106605030448401 : Int) * (58256248825823510359433826209772902230962412199957318615598905375127845589447818804152559002120207 : Int) * (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) = (4084759609329446962412747913192341373842033263418422023962491056729239185025314722244262184790739152825339950912939007 : Int) * 1227409668615827735780625 * 174762756126010160781763581301240555952455747516815912262849710114425649830690845402843780517578125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH1) = N3.frac (4084759609329446962412747913192341373842033263418422023962491056729239185025314722244262184790739152825339950912939007) (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 + (4084759609329446962412747913192341373842033263418422023962491056729239185025314722244262184790739152825339950912939007 : Int) * 1) * (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) = (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132 : Int) * 1 * 214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH1)) = N3.frac (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132) (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132 : Int) * 214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 = (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132 : Int) * 214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F03LogY ^ 2) * q11EdgeS004G011082F03LogH1)) = q11EdgeS004G011082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 0 5 q11EdgeS004G011082F03LogH1 q11EdgeS004G011082F03LogH0 q11EdgeS004G011082F03LogH1_exact hBridge32
theorem q11EdgeS004G011082F03LogP0_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F03LogP0 := by
  have hBridge1 : q11EdgeS004G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082F03LogP1_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F03LogP1 := by
  have hBridge1 : q11EdgeS004G011082F03LogP1 = N3.frac (70117106605030448401) (1227409668615827735780625) := rfl
  have hBridge2 : q11EdgeS004G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt4 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge8 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge10 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70117106605030448401 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1 * 1227409668615827735780625 := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogP0 * (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70117106605030448401 : Int) * 1227409668615827735780625 = (70117106605030448401 : Int) * 1227409668615827735780625 := rfl
  have hBridge19 : (q11EdgeS004G011082F03LogP0 * (q11EdgeS004G011082F03LogY ^ 2)) = q11EdgeS004G011082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 0 q11EdgeS004G011082F03LogP0 q11EdgeS004G011082F03LogP1 q11EdgeS004G011082F03LogP0_exact hBridge19
theorem q11EdgeS004G011082F03LogP2_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F03LogP2 := by
  have hBridge1 : q11EdgeS004G011082F03LogP2 = N3.frac (4916408638661204533582738504315123456801) (1506534494611616057818621104321691276878125390625) := rfl
  have hBridge2 : q11EdgeS004G011082F03LogP1 = N3.frac (70117106605030448401) (1227409668615827735780625) := rfl
  have hBridge3 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt4 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge8 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge10 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge9.trans hBridge8
  have hInt11 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1506534494611616057818621104321691276878125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70117106605030448401 : Int) * (70117106605030448401 : Int) * (1506534494611616057818621104321691276878125390625 : Int) = (4916408638661204533582738504315123456801 : Int) * 1227409668615827735780625 * 1227409668615827735780625 := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogP1 * (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (4916408638661204533582738504315123456801) (1506534494611616057818621104321691276878125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1506534494611616057818621104321691276878125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1506534494611616057818621104321691276878125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4916408638661204533582738504315123456801 : Int) * 1506534494611616057818621104321691276878125390625 = (4916408638661204533582738504315123456801 : Int) * 1506534494611616057818621104321691276878125390625 := rfl
  have hBridge19 : (q11EdgeS004G011082F03LogP1 * (q11EdgeS004G011082F03LogY ^ 2)) = q11EdgeS004G011082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 1 q11EdgeS004G011082F03LogP1 q11EdgeS004G011082F03LogP2 q11EdgeS004G011082F03LogP1_exact hBridge19
theorem q11EdgeS004G011082F03LogP3_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F03LogP3 := by
  have hBridge1 : q11EdgeS004G011082F03LogP3 = N3.frac (344724348630900299540639998753683309122909356379982183025201) (1849135004789557181162702245305543715983762912139635645867570617431640625) := rfl
  have hBridge2 : q11EdgeS004G011082F03LogP2 = N3.frac (4916408638661204533582738504315123456801) (1506534494611616057818621104321691276878125390625) := rfl
  have hBridge3 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt4 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge8 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge10 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge9.trans hBridge8
  have hInt11 : (1506534494611616057818621104321691276878125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1849135004789557181162702245305543715983762912139635645867570617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4916408638661204533582738504315123456801 : Int) * (70117106605030448401 : Int) * (1849135004789557181162702245305543715983762912139635645867570617431640625 : Int) = (344724348630900299540639998753683309122909356379982183025201 : Int) * 1506534494611616057818621104321691276878125390625 * 1227409668615827735780625 := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogP2 * (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (344724348630900299540639998753683309122909356379982183025201) (1849135004789557181162702245305543715983762912139635645867570617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1849135004789557181162702245305543715983762912139635645867570617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849135004789557181162702245305543715983762912139635645867570617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344724348630900299540639998753683309122909356379982183025201 : Int) * 1849135004789557181162702245305543715983762912139635645867570617431640625 = (344724348630900299540639998753683309122909356379982183025201 : Int) * 1849135004789557181162702245305543715983762912139635645867570617431640625 := rfl
  have hBridge19 : (q11EdgeS004G011082F03LogP2 * (q11EdgeS004G011082F03LogY ^ 2)) = q11EdgeS004G011082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 2 q11EdgeS004G011082F03LogP2 q11EdgeS004G011082F03LogP3 q11EdgeS004G011082F03LogP2_exact hBridge19
theorem q11EdgeS004G011082F03LogP4_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F03LogP4 := by
  have hBridge1 : q11EdgeS004G011082F03LogP4 = N3.frac (24171073902302518405219064775850513244658896038670328917548349524434211713153601) (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625) := rfl
  have hBridge2 : q11EdgeS004G011082F03LogP3 = N3.frac (344724348630900299540639998753683309122909356379982183025201) (1849135004789557181162702245305543715983762912139635645867570617431640625) := rfl
  have hBridge3 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt4 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge8 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge10 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge9.trans hBridge8
  have hInt11 : (1849135004789557181162702245305543715983762912139635645867570617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344724348630900299540639998753683309122909356379982183025201 : Int) * (70117106605030448401 : Int) * (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 : Int) = (24171073902302518405219064775850513244658896038670328917548349524434211713153601 : Int) * 1849135004789557181162702245305543715983762912139635645867570617431640625 * 1227409668615827735780625 := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogP3 * (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (24171073902302518405219064775850513244658896038670328917548349524434211713153601) (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24171073902302518405219064775850513244658896038670328917548349524434211713153601 : Int) * 2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 = (24171073902302518405219064775850513244658896038670328917548349524434211713153601 : Int) * 2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 := rfl
  have hBridge19 : (q11EdgeS004G011082F03LogP3 * (q11EdgeS004G011082F03LogY ^ 2)) = q11EdgeS004G011082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 3 q11EdgeS004G011082F03LogP3 q11EdgeS004G011082F03LogP4 q11EdgeS004G011082F03LogP3_exact hBridge19
theorem q11EdgeS004G011082F03LogP5_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F03LogP5 := by
  have hBridge1 : q11EdgeS004G011082F03LogP5 = N3.frac (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001) (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625) := rfl
  have hBridge2 : q11EdgeS004G011082F03LogP4 = N3.frac (24171073902302518405219064775850513244658896038670328917548349524434211713153601) (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625) := rfl
  have hBridge3 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt4 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge8 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge10 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge9.trans hBridge8
  have hInt11 : (2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24171073902302518405219064775850513244658896038670328917548349524434211713153601 : Int) * (70117106605030448401 : Int) * (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 : Int) = (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001 : Int) * 2269646183454677412750176380535591635746178539179427431985061170317216231567413576660308837890625 * 1227409668615827735780625 := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogP4 * (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001) (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001 : Int) * 2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 = (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001 : Int) * 2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 := rfl
  have hBridge19 : (q11EdgeS004G011082F03LogP4 * (q11EdgeS004G011082F03LogY ^ 2)) = q11EdgeS004G011082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 4 q11EdgeS004G011082F03LogP4 q11EdgeS004G011082F03LogP5 q11EdgeS004G011082F03LogP4_exact hBridge19
theorem q11EdgeS004G011082F03LogP6_exact : (q11EdgeS004G011082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F03LogP6 := by
  have hBridge1 : q11EdgeS004G011082F03LogP6 = N3.frac (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401) (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625) := rfl
  have hBridge2 : q11EdgeS004G011082F03LogP5 = N3.frac (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001) (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625) := rfl
  have hBridge3 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hInt4 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge8 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge10 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge9.trans hBridge8
  have hInt11 : (2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1694805765565815008529497695170422857296852331948388840336954624528238083083538854232995602817842001 : Int) * (70117106605030448401 : Int) * (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 : Int) = (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401 : Int) * 2785785669909283766410823976383540988418631854025056402065712688201913142918609097217594942983076930881619358062744140625 * 1227409668615827735780625 := rfl
  have hBridge15 : (q11EdgeS004G011082F03LogP5 * (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401) (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401 : Int) * 3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 = (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401 : Int) * 3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 := rfl
  have hBridge19 : (q11EdgeS004G011082F03LogP5 * (q11EdgeS004G011082F03LogY ^ 2)) = q11EdgeS004G011082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03LogY ^ 2) 5 q11EdgeS004G011082F03LogP5 q11EdgeS004G011082F03LogP6 q11EdgeS004G011082F03LogP5_exact hBridge19
def q11EdgeS004G011082F03LogPositive : QI := ⟨((3827237853741 : Rat) / 1099511627776), ((3827237853743 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F03LogPositive_exact : logPos q11EdgeS004G011082F03LogArgument q11EdgeS004G011082F03LogK = q11EdgeS004G011082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082F03LogArgument q11EdgeS004G011082F03LogK q11EdgeS004G011082F03LogDown q11EdgeS004G011082F03LogUp q11EdgeS004G011082F03LogY q11EdgeS004G011082F03LogH0 q11EdgeS004G011082F03LogP6 q11EdgeS004G011082F03LogPositive
    q11EdgeS004G011082F03LogDown_exact q11EdgeS004G011082F03LogUp_exact q11EdgeS004G011082F03LogY_exact q11EdgeS004G011082F03LogH0_exact q11EdgeS004G011082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03LogDown = N3.frac (558129409687) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082F03LogUp = N3.frac (1116258819375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082F03LogY = N3.frac (8373595799) (1107885223575) := rfl
  have hBridge7 : q11EdgeS004G011082F03LogH0 = N3.frac (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132) (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125) := rfl
  have hBridge8 : q11EdgeS004G011082F03LogP6 = N3.frac (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401) (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (558129409687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558129409686 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1107885223575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1107885223574 rfl
  have hInt15 : (0 : Int) * 1107885223575 ≤ (8373595799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8373595799 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G011082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8373595799 : Int) * (214509581342624179460595858929445848449608494793192761381083839482604041243917925800477054871881714417037515910782211767132 : Int) * (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) = (1796216529175846608767067570368404393975632355194992280497853076358323533340493877783668378871081207067423077255921587257184881478468 : Int) * 1107885223575 * 214505496583014850013633446181532656108234652759929342959059876991547312004732900485754810609696923677884690570831298828125 := rfl
  have hBridge21 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0) = N3.frac (1796216529175846608767067570368404393975632355194992280497853076358323533340493877783668378871081207067423077255921587257184881478468) (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1796216529175846608767067570368404393975632355194992280497853076358323533340493877783668378871081207067423077255921587257184881478468 : Int) * (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) = (3592433058351693217534135140736808787951264710389984560995706152716647066680987755567336757742162414134846154511843174514369762956936 : Int) * 1 * 237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) = N3.frac (3592433058351693217534135140736808787951264710389984560995706152716647066680987755567336757742162414134846154511843174514369762956936) (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3788192239598861908929280776372163089162080423278987555150122801174439303148947050841913353276343612434893518856474160021519361905189217542111873626708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8373595799 : Int) * (118834876538998493222338834106637857694163221888666568011739521183808722073915781191891707098807632777709350988201090401 : Int) * (3788192239598861908929280776372163089162080423278987555150122801174439303148947050841913353276343612434893518856474160021519361905189217542111873626708984375 : Int) = (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * 1107885223575 * 3419300265938075659318444824373343334273723773705027912688146533188984547513258903735544709606082907752074825623909540390874385893344879150390625 := rfl
  have hBridge31 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) = N3.frac (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399) (3788192239598861908929280776372163089162080423278987555150122801174439303148947050841913353276343612434893518856474160021519361905189217542111873626708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1107885223575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8373595799 : Int) * (8373595799 : Int) * (1227409668615827735780625 : Int) = (70117106605030448401 : Int) * 1107885223575 * 1107885223575 := rfl
  have hBridge36 : (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) = N3.frac (70117106605030448401) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G011082F03LogY ^ 2) = (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogY) := pow_two q11EdgeS004G011082F03LogY
  have hBridge38 : (q11EdgeS004G011082F03LogY ^ 2) = N3.frac (70117106605030448401) (1227409668615827735780625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1227409668615827735780625 - (70117106605030448401 : Int) * 1) * (1227409668615827735780625 : Int) = (1227339551509222705332224 : Int) * 1 * 1227409668615827735780625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2)) = N3.frac (1227339551509222705332224) (1227409668615827735780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3788192239598861908929280776372163089162080423278987555150122801174439303148947050841913353276343612434893518856474160021519361905189217542111873626708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1227409668615827735780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3787975835014560529202704776717566161946912564157265853130116978111818919538327710011416189825274419630344480960869945303971032774737920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1227339551509222705332224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * 1227409668615827735780625 * (3787975835014560529202704776717566161946912564157265853130116978111818919538327710011416189825274419630344480960869945303971032774737920000000000000000000000 : Int) = (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * 3788192239598861908929280776372163089162080423278987555150122801174439303148947050841913353276343612434893518856474160021519361905189217542111873626708984375 * (1227339551509222705332224 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))) = N3.frac (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399) (3787975835014560529202704776717566161946912564157265853130116978111818919538327710011416189825274419630344480960869945303971032774737920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3787975835014560529202704776717566161946912564157265853130116978111818919538327710011416189825274419630344480960869945303971032774737920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * (1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 : Int) = (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * 1 * 3787975835014560529202704776717566161946912564157265853130116978111818919538327710011416189825274419630344480960869945303971032774737920000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2)))) = N3.frac (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399) (1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G011082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G011082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G011082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G011082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1116258819375 : Int) * 549755813888 - (558129409687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G011082F03LogUp - q11EdgeS004G011082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1116258819374 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (558129409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1116258819374 : Int) = (1 : Int) * 1099511627776 * (558129409687 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G011082F03LogUp - q11EdgeS004G011082F03LogDown) / q11EdgeS004G011082F03LogDown) = N3.frac (1) (1116258819374) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3592433058351693217534135140736808787951264710389984560995706152716647066680987755567336757742162414134846154511843174514369762956936 : Int) * 1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 - (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * 237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875) * (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 : Int) = (734855863110712072399475856584061837431298544909176300224807899911115513619001058362230203239346952682762119184133137649103007530595675110816126601571665703 : Int) * 237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 * 1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) = N3.frac (734855863110712072399475856584061837431298544909176300224807899911115513619001058362230203239346952682762119184133137649103007530595675110816126601571665703) (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G011082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((734855863110712072399475856584061837431298544909176300224807899911115513619001058362230203239346952682762119184133137649103007530595675110816126601571665703 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000) * (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 : Int) = (169212445275906656812673002272069537899064412837116464791365331507374502619829583215494939856635370340547723522063137696637723873773372318923264456611730360103 : Int) * 48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogK : Rat) * L2.lo)) = N3.frac (169212445275906656812673002272069537899064412837116464791365331507374502619829583215494939856635370340547723522063137696637723873773372318923264456611730360103) (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3592433058351693217534135140736808787951264710389984560995706152716647066680987755567336757742162414134846154511843174514369762956936 : Int) * 1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 + (995075222961641442513906434229900683202204981627243219614849837267012221977699752868227611425514071736561722277817149149032825399 : Int) * 237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875) * (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) = (440913517866427243439685544598753969677335556373823954415825782574582742290491799154713109767584608522809659851890314495295214004458451223257869751154021711 : Int) * 237647470039939805654899382320925036748635137671496810925400903892592392145553790912818694454955858351862991696135127875804901123046875 * 1893987917507280264601352388358783080973456282078632926565058489055909459769163855005708094912637209815172240480434972651985516387368960000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) = N3.frac (440913517866427243439685544598753969677335556373823954415825782574582742290491799154713109767584608522809659851890314495295214004458451223257869751154021711) (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1116258819374 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((440913517866427243439685544598753969677335556373823954415825782574582742290491799154713109767584608522809659851890314495295214004458451223257869751154021711 : Int) * 1116258819374 + (1 : Int) * 29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000) * (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) = (440913517892556859101731785343621520633853280771980398292575514268480787164924398730356266344336692487262829944558730751490284566336467223257869751154021711 : Int) * 29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 * 1116258819374 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogUp - q11EdgeS004G011082F03LogDown) / q11EdgeS004G011082F03LogDown)) = N3.frac (440913517892556859101731785343621520633853280771980398292575514268480787164924398730356266344336692487262829944558730751490284566336467223257869751154021711) (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G011082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((440913517892556859101731785343621520633853280771980398292575514268480787164924398730356266344336692487262829944558730751490284566336467223257869751154021711 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000) * (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Int) = (101527467165570123703411684704282967737988025989999979790211845812466567786236783196667287086784176342041679194980234531300431066828995946404929752519076648271 : Int) * 29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogUp - q11EdgeS004G011082F03LogDown) / q11EdgeS004G011082F03LogDown)) + ((q11EdgeS004G011082F03LogK : Rat) * L2.hi)) = N3.frac (101527467165570123703411684704282967737988025989999979790211845812466567786236783196667287086784176342041679194980234531300431066828995946404929752519076648271) (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3827237853741 : Int) * 48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 ≤ (169212445275906656812673002272069537899064412837116464791365331507374502619829583215494939856635370340547723522063137696637723873773372318923264456611730360103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29413048036766011205930046850957073003033408580832921999770164133529455349356983007326185658226651320566283852176706331146851275614140084887773852848177020928 rfl
  have hInt114 : (169212445275906656812673002272069537899064412837116464791365331507374502619829583215494939856635370340547723522063137696637723873773372318923264456611730360103 : Int) * 1099511627776 < ((3827237853741 : Int)+1) * 48612356549353526791434711301208765744985377906684911781836501219101676134075205611813174436091021718589420838997830964734294920609136640000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19199308512587515585504664450251692741951969325851989782066337085572220784718222604486988777864370398023136986821124633587443644994996555112226147151822979071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogK : Rat) * L2.lo))) = N3.frac (3827237853741) 1099511627776 := root129_rdn_cert (3827237853741 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3827237853743 : Int)-1) * 29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 < (101527467165570123703411684704282967737988025989999979790211845812466567786236783196667287086784176342041679194980234531300431066828995946404929752519076648271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17210231302534804250069836438494664209743764040605662173085903833386047269728925161056843191626045577390448258586074427370933257861983295182802032957425975295 rfl
  have hInt118 : (101527467165570123703411684704282967737988025989999979790211845812466567786236783196667287086784176342041679194980234531300431066828995946404929752519076648271 : Int) * 1099511627776 ≤ (3827237853743 : Int) * 29167413929612116074860826780725259446991226744010947069101900731461005680445123367087904661654613031153652503398698578840576952365481984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11957182627077311824790990342230595237247462703405284896015996898074958410716198206031061470028567453763204244812624151469643694503498688817197967042574024704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogUp - q11EdgeS004G011082F03LogDown) / q11EdgeS004G011082F03LogDown)) + ((q11EdgeS004G011082F03LogK : Rat) * L2.hi))) = N3.frac (3827237853743) 1099511627776 := root129_rup_cert (3827237853743 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G011082F03LogPositive.lo = N3.frac (3827237853741) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G011082F03LogPositive.hi = N3.frac (3827237853743) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3827237853741 : Int) * 1099511627776 = (3827237853741 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogK : Rat) * L2.lo))) = q11EdgeS004G011082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3827237853743 : Int) * 1099511627776 = (3827237853743 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082F03LogY * q11EdgeS004G011082F03LogP6) / ((1 : Rat) - (q11EdgeS004G011082F03LogY ^ 2))))) + ((q11EdgeS004G011082F03LogUp - q11EdgeS004G011082F03LogDown) / q11EdgeS004G011082F03LogDown)) + ((q11EdgeS004G011082F03LogK : Rat) * L2.hi))) = q11EdgeS004G011082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G011082F03LogValue : QI := ⟨((3827237853741 : Rat) / 1099511627776), ((3827237853743 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F03LogValue_exact : logI q11EdgeS004G011082F03LogArgument = q11EdgeS004G011082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082F03LogArgument q11EdgeS004G011082F03LogK q11EdgeS004G011082F03LogPositive q11EdgeS004G011082F03LogValue q11EdgeS004G011082F03LogK_exact q11EdgeS004G011082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03LogArgument = N3.frac (995112154190771046262031099856120576951892281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (995112154190771046262031099856120576951892281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995112154190771046262031099856120576951892280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F03LogPositive.lo = N3.frac (3827237853741) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082F03LogPositive.hi = N3.frac (3827237853743) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082F03LogValue.lo = N3.frac (3827237853741) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082F03LogValue.hi = N3.frac (3827237853743) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827237853741 : Int) * 1099511627776 = (3827237853741 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082F03LogPositive.lo = q11EdgeS004G011082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3827237853743 : Int) * 1099511627776 = (3827237853743 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082F03LogPositive.hi = q11EdgeS004G011082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082F03AtanMagnitude : Rat := ((10440824067273622879303 : Rat) / 1247882177350000000000)
def q11EdgeS004G011082F03AtanReduced : Rat := ((1247882177350000000000 : Rat) / 10440824067273622879303)
def q11EdgeS004G011082F03AtanRatio : Rat := ((1247882177350000000000 : Rat) / 10440824067273622879303)
def q11EdgeS004G011082F03AtanDown : Rat := ((65706545539 : Rat) / 549755813888)
def q11EdgeS004G011082F03AtanUp : Rat := ((131413091079 : Rat) / 1099511627776)
def q11EdgeS004G011082F03AtanIndex : Nat := 0
theorem q11EdgeS004G011082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082F03AtanArgument = q11EdgeS004G011082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082F03AtanArgument = N3.frac (10440824067273622879303) (1247882177350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (0 : Int) * 1247882177350000000000 ≤ (10440824067273622879303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10440824067273622879303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082F03AtanMagnitude = N3.frac (10440824067273622879303) (1247882177350000000000) := rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10440824067273622879303 : Int) * 1247882177350000000000 = (10440824067273622879303 : Int) * 1247882177350000000000 := rfl
  have hBridge11 : q11EdgeS004G011082F03AtanArgument = q11EdgeS004G011082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082F03AtanMagnitude = q11EdgeS004G011082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G011082F03AtanMagnitude = N3.frac (10440824067273622879303) (1247882177350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (1 : Int) * 1247882177350000000000 < (10440824067273622879303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9192941889923622879302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1247882177350000000000 * (10440824067273622879303 : Int) = (1247882177350000000000 : Int) * 1 * (10440824067273622879303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082F03AtanMagnitude) = N3.frac (1247882177350000000000) (10440824067273622879303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082F03AtanReduced = N3.frac (1247882177350000000000) (10440824067273622879303) := rfl
  have hInt14 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1247882177350000000000 : Int) * 10440824067273622879303 = (1247882177350000000000 : Int) * 10440824067273622879303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082F03AtanMagnitude) = q11EdgeS004G011082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082F03AtanIndex_exact : atIdx q11EdgeS004G011082F03AtanReduced = q11EdgeS004G011082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G011082F03AtanReduced = N3.frac (1247882177350000000000) (10440824067273622879303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10440824067273622879303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10440824067273622879302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1247882177350000000000 : Int) * 8 < (1 : Int) * 10440824067273622879303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457766648473622879302 rfl
  have hBridge13 : q11EdgeS004G011082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G011082F03AtanIndex]
theorem q11EdgeS004G011082F03AtanRatio_exact : (q11EdgeS004G011082F03AtanReduced - (q11EdgeS004G011082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082F03AtanReduced * ((q11EdgeS004G011082F03AtanIndex : Rat) / 4)) = q11EdgeS004G011082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G011082F03AtanReduced = N3.frac (1247882177350000000000) (10440824067273622879303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G011082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G011082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G011082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1247882177350000000000 : Int) * 1 - (0 : Int) * 10440824067273622879303) * (10440824067273622879303 : Int) = (1247882177350000000000 : Int) * 10440824067273622879303 * 1 := rfl
  have hBridge16 : (q11EdgeS004G011082F03AtanReduced - ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247882177350000000000) (10440824067273622879303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247882177350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10440824067273622879303 * 1 := rfl
  have hBridge22 : (q11EdgeS004G011082F03AtanReduced * ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082F03AtanReduced * ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1247882177350000000000 : Int) * 1 * (10440824067273622879303 : Int) = (1247882177350000000000 : Int) * 10440824067273622879303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F03AtanReduced - ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F03AtanReduced * ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1247882177350000000000) (10440824067273622879303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082F03AtanRatio = N3.frac (1247882177350000000000) (10440824067273622879303) := rfl
  have hInt35 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10440824067273622879303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1247882177350000000000 : Int) * 10440824067273622879303 = (1247882177350000000000 : Int) * 10440824067273622879303 := rfl
  have hBridge38 : ((q11EdgeS004G011082F03AtanReduced - ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F03AtanReduced * ((q11EdgeS004G011082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082F03AtanDown_exact : rdn q11EdgeS004G011082F03AtanRatio = q11EdgeS004G011082F03AtanDown := by
  have hBridge1 : q11EdgeS004G011082F03AtanRatio = N3.frac (1247882177350000000000) (10440824067273622879303) := rfl
  have hInt2 : 0 < (10440824067273622879303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131413091078 : Int) * 10440824067273622879303 ≤ (1247882177350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8754615488730259841366 rfl
  have hInt4 : (1247882177350000000000 : Int) * 1099511627776 < ((131413091078 : Int)+1) * 10440824067273622879303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1686208578543363037936 rfl
  have hBridge5 : (rdn q11EdgeS004G011082F03AtanRatio) = N3.frac (131413091078) 1099511627776 := root129_rdn_cert (131413091078 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131413091078 : Int) * 549755813888 = (65706545539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082F03AtanRatio) = q11EdgeS004G011082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082F03AtanUp_exact : rup q11EdgeS004G011082F03AtanRatio = q11EdgeS004G011082F03AtanUp := by
  have hBridge1 : q11EdgeS004G011082F03AtanRatio = N3.frac (1247882177350000000000) (10440824067273622879303) := rfl
  have hInt2 : 0 < (10440824067273622879303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131413091079 : Int)-1) * 10440824067273622879303 < (1247882177350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8754615488730259841365 rfl
  have hInt4 : (1247882177350000000000 : Int) * 1099511627776 ≤ (131413091079 : Int) * 10440824067273622879303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1686208578543363037937 rfl
  have hBridge5 : (rup q11EdgeS004G011082F03AtanRatio) = N3.frac (131413091079) 1099511627776 := root129_rup_cert (131413091079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F03AtanUp = N3.frac (131413091079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131413091079 : Int) * 1099511627776 = (131413091079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082F03AtanRatio) = q11EdgeS004G011082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082F03AtanH0 : Rat := ((8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G011082F03AtanH1 : Rat := ((9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G011082F03AtanH2 : Rat := ((18938574521998867455393808556222842445799335642717158580837032292048197117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G011082F03AtanH3 : Rat := ((8943743066469694842100892871020257841507524194799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G011082F03AtanH4 : Rat := ((3285689852800212103237295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G011082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F03AtanP1 : Rat := ((4317350126668680800521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G011082F03AtanP2 : Rat := ((18639512116246074153213374444277405393871441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G011082F03AtanP3 : Rat := ((80473299996117398775593409136080482584107084375318364475239820761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G011082F03AtanP4 : Rat := ((347431411931684201776570819063586608688561298443898096049365739214256577315922035416481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G011082F03AtanP5 : Rat := ((1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G011082F03AtanP6 : Rat := ((6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G011082F03AtanH6_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 6 0 = q11EdgeS004G011082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082F03AtanH5_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 5 1 = q11EdgeS004G011082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4317350126668680800521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH6)) = q11EdgeS004G011082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F03AtanDown ^ 2) 5 0 q11EdgeS004G011082F03AtanH6 q11EdgeS004G011082F03AtanH5 q11EdgeS004G011082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ba00848ccb4fc7a1 : q11EdgeS004G011082F03AtanH4 = N3.frac (3285689852800212103237295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanH4_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 4 2 = q11EdgeS004G011082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH4 = N3.frac (3285689852800212103237295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba00848ccb4fc7a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4317350126668680800521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4317350126668680800521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH5) = N3.frac (-4317350126668680800521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4317350126668680800521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3285689852800212103237295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH5)) = N3.frac (3285689852800212103237295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3285689852800212103237295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3285689852800212103237295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH5)) = q11EdgeS004G011082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F03AtanDown ^ 2) 4 1 q11EdgeS004G011082F03AtanH5 q11EdgeS004G011082F03AtanH4 q11EdgeS004G011082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2e6e372fdeff657 : q11EdgeS004G011082F03AtanH3 = N3.frac (8943743066469694842100892871020257841507524194799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanH3_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 3 3 = q11EdgeS004G011082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH3 = N3.frac (8943743066469694842100892871020257841507524194799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2e6e372fdeff657
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F03AtanH4 = N3.frac (3285689852800212103237295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba00848ccb4fc7a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4317350126668680800521 : Int) * (3285689852800212103237295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14185473502180994897772433058820477516222630695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH4) = N3.frac (-14185473502180994897772433058820477516222630695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14185473502180994897772433058820477516222630695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8943743066469694842100892871020257841507524194799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH4)) = N3.frac (8943743066469694842100892871020257841507524194799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8943743066469694842100892871020257841507524194799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8943743066469694842100892871020257841507524194799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH4)) = q11EdgeS004G011082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F03AtanDown ^ 2) 3 2 q11EdgeS004G011082F03AtanH4 q11EdgeS004G011082F03AtanH3 q11EdgeS004G011082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c7dd9ff2661de2a : q11EdgeS004G011082F03AtanH2 = N3.frac (18938574521998867455393808556222842445799335642717158580837032292048197117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanH2_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 2 4 = q11EdgeS004G011082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH2 = N3.frac (18938574521998867455393808556222842445799335642717158580837032292048197117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c7dd9ff2661de2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F03AtanH3 = N3.frac (8943743066469694842100892871020257841507524194799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2e6e372fdeff657
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4317350126668680800521 : Int) * (8943743066469694842100892871020257841507524194799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-38613270260915072675066938801814421679027685627830590014696971264690279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH3) = N3.frac (-38613270260915072675066938801814421679027685627830590014696971264690279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-38613270260915072675066938801814421679027685627830590014696971264690279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18938574521998867455393808556222842445799335642717158580837032292048197117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH3)) = N3.frac (18938574521998867455393808556222842445799335642717158580837032292048197117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18938574521998867455393808556222842445799335642717158580837032292048197117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18938574521998867455393808556222842445799335642717158580837032292048197117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH3)) = q11EdgeS004G011082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F03AtanDown ^ 2) 2 3 q11EdgeS004G011082F03AtanH3 q11EdgeS004G011082F03AtanH2 q11EdgeS004G011082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c09209d380c44401 : q11EdgeS004G011082F03AtanH1 = N3.frac (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanH1_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 1 5 = q11EdgeS004G011082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH1 = N3.frac (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c09209d380c44401
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F03AtanH2 = N3.frac (18938574521998867455393808556222842445799335642717158580837032292048197117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c7dd9ff2661de2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4317350126668680800521 : Int) * (18938574521998867455393808556222842445799335642717158580837032292048197117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-81764457111476061352498576364956673082132019430524372892640820194956963664441502652910364297957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH2) = N3.frac (-81764457111476061352498576364956673082132019430524372892640820194956963664441502652910364297957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-81764457111476061352498576364956673082132019430524372892640820194956963664441502652910364297957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH2)) = N3.frac (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH2)) = q11EdgeS004G011082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F03AtanDown ^ 2) 1 4 q11EdgeS004G011082F03AtanH2 q11EdgeS004G011082F03AtanH1 q11EdgeS004G011082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3c56c0d5e29a8ca0 : q11EdgeS004G011082F03AtanH0 = N3.frac (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanH0_exact : hsum (-q11EdgeS004G011082F03AtanDown ^ 2) 0 6 = q11EdgeS004G011082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge8 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (-4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F03AtanH0 = N3.frac (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3c56c0d5e29a8ca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F03AtanH1 = N3.frac (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c09209d380c44401
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4317350126668680800521 : Int) * (9555208302609817474453165762017202281473038774795780116516863308846698439759932853896000613872923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-41253179775618125939101415346074891632553483217315626045321289774179261235137092690485991437004727286203151569806192883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH1) = N3.frac (-41253179775618125939101415346074891632553483217315626045321289774179261235137092690485991437004727286203151569806192883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-41253179775618125939101415346074891632553483217315626045321289774179261235137092690485991437004727286203151569806192883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH1)) = N3.frac (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F03AtanDown ^ 2)) * q11EdgeS004G011082F03AtanH1)) = q11EdgeS004G011082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F03AtanDown ^ 2) 0 5 q11EdgeS004G011082F03AtanH1 q11EdgeS004G011082F03AtanH0 q11EdgeS004G011082F03AtanH1_exact hBridge33
theorem q11EdgeS004G011082F03AtanP0_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b27e1a2364c75ae4 : q11EdgeS004G011082F03AtanP1 = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanP1_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP1 = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b27e1a2364c75ae4
  have hBridge2 : q11EdgeS004G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge10 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4317350126668680800521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03AtanP0 * (q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4317350126668680800521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4317350126668680800521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F03AtanP0 * (q11EdgeS004G011082F03AtanDown ^ 2)) = q11EdgeS004G011082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03AtanDown ^ 2) 0 q11EdgeS004G011082F03AtanP0 q11EdgeS004G011082F03AtanP1 q11EdgeS004G011082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfbc8868216daae2 : q11EdgeS004G011082F03AtanP2 = N3.frac (18639512116246074153213374444277405393871441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanP2_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP2 = N3.frac (18639512116246074153213374444277405393871441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfbc8868216daae2
  have hBridge2 : q11EdgeS004G011082F03AtanP1 = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b27e1a2364c75ae4
  have hBridge3 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge10 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4317350126668680800521 : Int) * (4317350126668680800521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18639512116246074153213374444277405393871441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03AtanP1 * (q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (18639512116246074153213374444277405393871441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18639512116246074153213374444277405393871441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18639512116246074153213374444277405393871441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F03AtanP1 * (q11EdgeS004G011082F03AtanDown ^ 2)) = q11EdgeS004G011082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03AtanDown ^ 2) 1 q11EdgeS004G011082F03AtanP1 q11EdgeS004G011082F03AtanP2 q11EdgeS004G011082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f991e27bdbf1a846 : q11EdgeS004G011082F03AtanP3 = N3.frac (80473299996117398775593409136080482584107084375318364475239820761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanP3_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP3 = N3.frac (80473299996117398775593409136080482584107084375318364475239820761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f991e27bdbf1a846
  have hBridge2 : q11EdgeS004G011082F03AtanP2 = N3.frac (18639512116246074153213374444277405393871441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfbc8868216daae2
  have hBridge3 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge10 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18639512116246074153213374444277405393871441 : Int) * (4317350126668680800521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (80473299996117398775593409136080482584107084375318364475239820761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03AtanP2 * (q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (80473299996117398775593409136080482584107084375318364475239820761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80473299996117398775593409136080482584107084375318364475239820761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (80473299996117398775593409136080482584107084375318364475239820761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F03AtanP2 * (q11EdgeS004G011082F03AtanDown ^ 2)) = q11EdgeS004G011082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03AtanDown ^ 2) 2 q11EdgeS004G011082F03AtanP2 q11EdgeS004G011082F03AtanP3 q11EdgeS004G011082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23c1c477cfa1a039 : q11EdgeS004G011082F03AtanP4 = N3.frac (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanP4_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP4 = N3.frac (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23c1c477cfa1a039
  have hBridge2 : q11EdgeS004G011082F03AtanP3 = N3.frac (80473299996117398775593409136080482584107084375318364475239820761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f991e27bdbf1a846
  have hBridge3 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge10 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80473299996117398775593409136080482584107084375318364475239820761 : Int) * (4317350126668680800521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03AtanP3 * (q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F03AtanP3 * (q11EdgeS004G011082F03AtanDown ^ 2)) = q11EdgeS004G011082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03AtanDown ^ 2) 3 q11EdgeS004G011082F03AtanP3 q11EdgeS004G011082F03AtanP4 q11EdgeS004G011082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e9d9a47957833d6 : q11EdgeS004G011082F03AtanP5 = N3.frac (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanP5_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP5 = N3.frac (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0e9d9a47957833d6
  have hBridge2 : q11EdgeS004G011082F03AtanP4 = N3.frac (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23c1c477cfa1a039
  have hBridge3 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge10 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347431411931684201776570819063586608688561298443898096049365739214256577315922035416481 : Int) * (4317350126668680800521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03AtanP4 * (q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F03AtanP4 * (q11EdgeS004G011082F03AtanDown ^ 2)) = q11EdgeS004G011082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03AtanDown ^ 2) 4 q11EdgeS004G011082F03AtanP4 q11EdgeS004G011082F03AtanP5 q11EdgeS004G011082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_576dc1297452753f : q11EdgeS004G011082F03AtanP6 = N3.frac (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanP6_exact : (q11EdgeS004G011082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G011082F03AtanP6 = N3.frac (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_576dc1297452753f
  have hBridge2 : q11EdgeS004G011082F03AtanP5 = N3.frac (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0e9d9a47957833d6
  have hBridge3 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65706545539 : Int) * (65706545539 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4317350126668680800521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F03AtanDown ^ 2) = (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanDown) := pow_two q11EdgeS004G011082F03AtanDown
  have hBridge10 : (q11EdgeS004G011082F03AtanDown ^ 2) = N3.frac (4317350126668680800521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1499983050311935406588907352539825112707160557694769791929134246890791405103324751067020983988122228716786601 : Int) * (4317350126668680800521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F03AtanP5 * (q11EdgeS004G011082F03AtanDown ^ 2)) = N3.frac (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F03AtanP5 * (q11EdgeS004G011082F03AtanDown ^ 2)) = q11EdgeS004G011082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F03AtanDown ^ 2) 5 q11EdgeS004G011082F03AtanP5 q11EdgeS004G011082F03AtanP6 q11EdgeS004G011082F03AtanP5_exact hBridge19
def q11EdgeS004G011082F03AtanSeries : QI := ⟨((2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Rat) / (45045 * 2 ^ 507)), ((2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G011082F03AtanShifted : QI := ⟨((2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Rat) / (45045 * 2 ^ 507)), ((2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G011082F03AtanPositive : QI := ⟨((522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G011082F03AtanValue : QI := ⟨((1596316167561 : Rat) / 1099511627776), ((1596316167563 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56c2bb58a6cdf301 : q11EdgeS004G011082F03AtanSeries.lo = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd14374d14036832 : q11EdgeS004G011082F03AtanSeries.hi = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanSeries_exact : atser q11EdgeS004G011082F03AtanRatio = q11EdgeS004G011082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082F03AtanRatio q11EdgeS004G011082F03AtanDown q11EdgeS004G011082F03AtanUp q11EdgeS004G011082F03AtanH0 q11EdgeS004G011082F03AtanP6 q11EdgeS004G011082F03AtanSeries
    q11EdgeS004G011082F03AtanDown_exact q11EdgeS004G011082F03AtanUp_exact q11EdgeS004G011082F03AtanH0_exact q11EdgeS004G011082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03AtanDown = N3.frac (65706545539) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082F03AtanUp = N3.frac (131413091079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082F03AtanH0 = N3.frac (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3c56c0d5e29a8ca0
  have hBridge7 : q11EdgeS004G011082F03AtanP6 = N3.frac (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_576dc1297452753f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (65706545539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65706545539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (65706545539 : Int) * (8696535714336821584175898517261772905781929497401101827038892255551351998812084332496741693246274165219074671560633323277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (571419319945612262605171797710703259017636706924272879347107075513499335662964893096705575636406282179046339818340221655581109211303 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanH0) = N3.frac (571419319945612262605171797710703259017636706924272879347107075513499335662964893096705575636406282179046339818340221655581109211303) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65706545539 : Int) * (6475952012265108533790996775128854556819256853764107801894456994726855474175967009065839278927892127149702145196397244947406619121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) = N3.frac (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) / (13 : Rat)) = N3.frac (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((571419319945612262605171797710703259017636706924272879347107075513499335662964893096705575636406282179046339818340221655581109211303 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanH0) - ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) / (13 : Rat))) = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((571419319945612262605171797710703259017636706924272879347107075513499335662964893096705575636406282179046339818340221655581109211303 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (425512435802276040416315649913206224530552163453989212848883328995697212080214614780546194430130467149841482273633065673870910679224014651219 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2245111601555345207021198149931565561532619343522522415649184047377716047346745078473367929744076678860547421236534105405931618591504064075309210340166572651 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanH0) + ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) / (13 : Rat))) = N3.frac (2245111601555345207021198149931565561532619343522522415649184047377716047346745078473367929744076678860547421236534105405931618591504064075309210340166572651) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((131413091079 : Int) * 549755813888 - (65706545539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G011082F03AtanUp - q11EdgeS004G011082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2245111601555345207021198149931565561532619343522522415649184047377716047346745078473367929744076678860547421236534105405931618591504064075309210340166572651 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanH0) + ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F03AtanUp - q11EdgeS004G011082F03AtanDown)) = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082F03AtanSeries.lo = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c2bb58a6cdf301
  have hBridge52 : q11EdgeS004G011082F03AtanSeries.hi = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd14374d14036832
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanH0) - ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) / (13 : Rat))) = q11EdgeS004G011082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanH0) + ((q11EdgeS004G011082F03AtanDown * q11EdgeS004G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F03AtanUp - q11EdgeS004G011082F03AtanDown)) = q11EdgeS004G011082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07a11cc6a3ffb9f4 : q11EdgeS004G011082F03AtanShifted.lo = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f44fed552d7bf8e5 : q11EdgeS004G011082F03AtanShifted.hi = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanShifted_exact : atanS q11EdgeS004G011082F03AtanReduced = q11EdgeS004G011082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082F03AtanReduced q11EdgeS004G011082F03AtanRatio q11EdgeS004G011082F03AtanIndex q11EdgeS004G011082F03AtanSeries q11EdgeS004G011082F03AtanShifted
    q11EdgeS004G011082F03AtanIndex_exact q11EdgeS004G011082F03AtanRatio_exact q11EdgeS004G011082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03AtanSeries.lo = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c2bb58a6cdf301
  have hBridge5 : q11EdgeS004G011082F03AtanSeries.hi = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd14374d14036832
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G011082F03AtanSeries.lo) = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G011082F03AtanSeries.hi) = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G011082F03AtanShifted.lo = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07a11cc6a3ffb9f4
  have hBridge17 : q11EdgeS004G011082F03AtanShifted.hi = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f44fed552d7bf8e5
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G011082F03AtanSeries.lo) = q11EdgeS004G011082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G011082F03AtanSeries.hi) = q11EdgeS004G011082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G011082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e4eacf2999ed590 : q11EdgeS004G011082F03AtanPositive.lo = N3.frac (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_702532b766007b95 : q11EdgeS004G011082F03AtanPositive.hi = N3.frac (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F03AtanPositive_exact : atanP q11EdgeS004G011082F03AtanMagnitude = q11EdgeS004G011082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082F03AtanMagnitude q11EdgeS004G011082F03AtanReduced q11EdgeS004G011082F03AtanShifted q11EdgeS004G011082F03AtanPositive
    q11EdgeS004G011082F03AtanReduced_exact q11EdgeS004G011082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03AtanMagnitude = N3.frac (10440824067273622879303) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (1 : Int) * 1247882177350000000000 < (10440824067273622879303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9192941889923622879302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082F03AtanShifted.lo = N3.frac (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07a11cc6a3ffb9f4
  have hBridge24 : q11EdgeS004G011082F03AtanShifted.hi = N3.frac (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f44fed552d7bf8e5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2245111601572510632246904188757564590733795268356805326212702556348718333143415594827754690285863689164807064283518285595429148050528167354663890615022754411 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F03AtanShifted.hi) = N3.frac (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2245111601552396405841088376971480494078720824386525689156447902132673285876804896793652042463647493733146617099185703933775341446384138664302187918633624981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F03AtanShifted.lo) = N3.frac (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082F03AtanPositive.lo = N3.frac (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e4eacf2999ed590
  have hBridge46 : q11EdgeS004G011082F03AtanPositive.hi = N3.frac (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_702532b766007b95
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F03AtanShifted.hi) = q11EdgeS004G011082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F03AtanShifted.lo) = q11EdgeS004G011082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082F03AtanValue_exact : atanI q11EdgeS004G011082F03AtanArgument = q11EdgeS004G011082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082F03AtanArgument q11EdgeS004G011082F03AtanMagnitude q11EdgeS004G011082F03AtanPositive q11EdgeS004G011082F03AtanValue
    q11EdgeS004G011082F03AtanMagnitude_exact q11EdgeS004G011082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03AtanArgument = N3.frac (10440824067273622879303) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (0 : Int) * 1247882177350000000000 ≤ (10440824067273622879303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10440824067273622879303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F03AtanPositive.lo = N3.frac (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e4eacf2999ed590
  have hBridge10 : q11EdgeS004G011082F03AtanPositive.hi = N3.frac (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_702532b766007b95
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596316167561 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61826537104765267633049764019912931198559953444767591412882756816981135731031058252503260824696917056892844221086851951514619572949036716995100963728465742201263275114496 rfl
  have hInt13 : (522641102044237622034425652597620876963346075696488583905862022815556175693759966287827700095558016218912873706698106293671879725226000113800600767471396905759061761038721 : Int) * 1099511627776 < ((1596316167561 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 298158521324633439727165396853131999982100791096272089842671099813610531405317978184793861511290272295796830306564377048998542832103227760756811939746734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS004G011082F03AtanPositive.lo) = N3.frac (1596316167561) 1099511627776 := root129_rdn_cert (1596316167561 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596316167563 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123667382008499761304666171343397020795074710841884479949915159702572136352508255927112993261993902726387003407736460244367271330196851247084055495526207210190240871350271 rfl
  have hInt17 : (522641102044621270458577716633856693754829204951825023562990886806969508699086554121740978099479663810303087940515733388461867072705260223997138264837332236135797399774847 : Int) * 1099511627776 ≤ (1596316167563 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236317676420898946055548989529647910385586033699155201305638696928019530783840780510184129073993286626302671119914768756145891074855413230667857407948992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS004G011082F03AtanPositive.hi) = N3.frac (1596316167563) 1099511627776 := root129_rup_cert (1596316167563 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082F03AtanValue.lo = N3.frac (1596316167561) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082F03AtanValue.hi = N3.frac (1596316167563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596316167561 : Int) * 1099511627776 = (1596316167561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082F03AtanPositive.lo) = q11EdgeS004G011082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596316167563 : Int) * 1099511627776 = (1596316167563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082F03AtanPositive.hi) = q11EdgeS004G011082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082F03 : EV := ⟨⟨((2843607350795 : Rat) / 549755813888), ((2843607350799 : Rat) / 549755813888)⟩, ⟨((3827237853741 : Rat) / 2199023255552), ((3827237853743 : Rat) / 2199023255552)⟩, ⟨((1596316167561 : Rat) / 1099511627776), ((1596316167563 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082F03AtU_exact : edge q11EdgeS004G011082F03U q11EdgeS004G011082Y = q11EdgeS004G011082F03 := by
  refine q11Edge082_exact q11EdgeS004G011082F03U q11EdgeS004G011082Y q11EdgeS004G011082F03LogArgument q11EdgeS004G011082F03AtanArgument q11EdgeS004G011082F03LogValue q11EdgeS004G011082F03AtanValue q11EdgeS004G011082F03
    q11EdgeS004G011082F03LogArgument_exact q11EdgeS004G011082F03AtanArgument_exact q11EdgeS004G011082F03LogValue_exact q11EdgeS004G011082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F03U = N3.frac (31322472201820868637909) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (31322472201820868637909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31322472201820868637909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082F03LogValue.lo = N3.frac (3827237853741) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082F03LogValue.hi = N3.frac (3827237853743) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3827237853741 : Int) * (2199023255552 : Int) = (3827237853741 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) = N3.frac (3827237853741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3827237853743 : Int) * (2199023255552 : Int) = (3827237853743 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) = N3.frac (3827237853743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082F03AtanValue.lo = N3.frac (1596316167561) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082F03AtanValue.hi = N3.frac (1596316167563) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3827237853741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1628214598189 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) - (1 : Rat)) = N3.frac (1628214598189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31322472201820868637909 : Int) * (1628214598189 : Int) * (12170496900550460366131466076160000 : Int) = (50999706490373887743427954168146801 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) - (1 : Rat))) = N3.frac (50999706490373887743427954168146801) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1596316167561 : Int) * (9508200703555047161040207872 : Int) = (9337567944914194307546953125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.lo) = N3.frac (9337567944914194307546953125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50999706490373887743427954168146801 : Int) * 9508200703555047161040207872 + (9337567944914194307546953125 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (62951793459864056457088054168146801 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.lo)) = N3.frac (62951793459864056457088054168146801) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3827237853743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1628214598191 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) - (1 : Rat)) = N3.frac (1628214598191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31322472201820868637909 : Int) * (1628214598191 : Int) * (12170496900550460366131466076160000 : Int) = (50999706490436532687831595905422619 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) - (1 : Rat))) = N3.frac (50999706490436532687831595905422619) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1596316167563 : Int) * (9508200703555047161040207872 : Int) = (9337567944925893202959609375 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.hi) = N3.frac (9337567944925893202959609375) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50999706490436532687831595905422619 : Int) * 9508200703555047161040207872 + (9337567944925893202959609375 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (62951793459941675987619895905422619 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.hi)) = N3.frac (62951793459941675987619895905422619) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5687214701590 : Int) * 12170496900550460366131466076160000 ≤ (62951793459864056457088054168146801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7573280901761948346048163742744576 rfl
  have hInt80 : (62951793459864056457088054168146801 : Int) * 1099511627776 < ((5687214701590 : Int)+1) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4597215998788512020083302333415423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.lo))) = N3.frac (5687214701590) 1099511627776 := root129_rdn_cert (5687214701590 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5687214701598 : Int)-1) * 12170496900550460366131466076160000 < (62951793459941675987619895905422619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7723378960182965334478286271545343 rfl
  have hInt84 : (62951793459941675987619895905422619 : Int) * 1099511627776 ≤ (5687214701598 : Int) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4447117940367495031653179804614656 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.hi))) = N3.frac (5687214701598) 1099511627776 := root129_rup_cert (5687214701598 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082F03.g.lo = N3.frac (2843607350795) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5687214701590 : Int) * 549755813888 = (2843607350795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.lo))) = q11EdgeS004G011082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082F03.g.hi = N3.frac (2843607350799) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5687214701598 : Int) * 549755813888 = (2843607350799 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F03AtanValue.hi))) = q11EdgeS004G011082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082F03.l.lo = N3.frac (3827237853741) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3827237853741 : Int) * 2199023255552 = (3827237853741 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.lo) = q11EdgeS004G011082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082F03.l.hi = N3.frac (3827237853743) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3827237853743 : Int) * 2199023255552 = (3827237853743 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F03LogValue.hi) = q11EdgeS004G011082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082F03.a.lo = N3.frac (1596316167561) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596316167561 : Int) * 1099511627776 = (1596316167561 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082F03AtanValue.lo = q11EdgeS004G011082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082F03.a.hi = N3.frac (1596316167563) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1596316167563 : Int) * 1099511627776 = (1596316167563 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082F03AtanValue.hi = q11EdgeS004G011082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082F03_exact : edge (q11EdgeS004G011082X + frequencyEdge 3) q11EdgeS004G011082Y = q11EdgeS004G011082F03 := by
  rw [q11EdgeS004G011082F03U_exact]
  exact q11EdgeS004G011082F03AtU_exact

end Li2Lean.P0.Q11Data
end
