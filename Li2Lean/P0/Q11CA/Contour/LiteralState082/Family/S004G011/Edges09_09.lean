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
def q11EdgeS004G011082F00U : Rat := ((14718968528329136022909 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082F00LogArgument : Rat := ((230662923894873563986568146537480353772822281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082F00AtanArgument : Rat := ((4906322842776378674303 : Rat) / 1247882177350000000000)
theorem q11EdgeS004G011082F00U_exact : q11EdgeS004G011082X + frequencyEdge 0 = q11EdgeS004G011082F00U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 2 + (1 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (14718968528329136022909 : Int) * 5534501224497244205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G011082X + frequencyEdge 0) = N3.frac (14718968528329136022909) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082F00U = N3.frac (14718968528329136022909) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14718968528329136022909 : Int) * 5534501224497244205000 = (14718968528329136022909 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X + frequencyEdge 0) = q11EdgeS004G011082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082F00LogArgument_exact : q11EdgeS004G011082F00U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082F00LogArgument := by
  have hBridge1 : q11EdgeS004G011082F00U = N3.frac (14718968528329136022909) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14718968528329136022909 : Int) * (14718968528329136022909 : Int) * (30630703803961495498646065639406082025000000 : Int) = (216648034537943572309365646537480353772822281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082F00U * q11EdgeS004G011082F00U) = N3.frac (216648034537943572309365646537480353772822281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00U ^ 2) = (q11EdgeS004G011082F00U * q11EdgeS004G011082F00U) := pow_two q11EdgeS004G011082F00U
  have hBridge8 : (q11EdgeS004G011082F00U ^ 2) = N3.frac (216648034537943572309365646537480353772822281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((216648034537943572309365646537480353772822281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (230662923894873563986568146537480353772822281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082F00U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (230662923894873563986568146537480353772822281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082F00LogArgument = N3.frac (230662923894873563986568146537480353772822281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230662923894873563986568146537480353772822281 : Int) * 30630703803961495498646065639406082025000000 = (230662923894873563986568146537480353772822281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082F00U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082F00AtanArgument_exact : q11EdgeS004G011082F00U / q11EdgeS004G011082Y = q11EdgeS004G011082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G011082F00U = N3.frac (14718968528329136022909) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14718968528329136022909 : Int) * 1106900244899448841 * (1247882177350000000000 : Int) = (4906322842776378674303 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082F00U / q11EdgeS004G011082Y) = N3.frac (4906322842776378674303) (1247882177350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082F00AtanArgument = N3.frac (4906322842776378674303) (1247882177350000000000) := rfl
  have hInt10 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4906322842776378674303 : Int) * 1247882177350000000000 = (4906322842776378674303 : Int) * 1247882177350000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082F00U / q11EdgeS004G011082Y) = q11EdgeS004G011082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082F00LogK : Int := 3
def q11EdgeS004G011082F00LogDown : Rat := ((16171514061 : Rat) / 17179869184)
def q11EdgeS004G011082F00LogUp : Rat := ((1034976899905 : Rat) / 1099511627776)
def q11EdgeS004G011082F00LogY : Rat := ((-1008355123 : Rat) / 33351383245)
theorem q11EdgeS004G011082F00LogK_exact : logRed q11EdgeS004G011082F00LogArgument = q11EdgeS004G011082F00LogK := by
  have hBridge1 : q11EdgeS004G011082F00LogArgument = N3.frac (230662923894873563986568146537480353772822281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6230564530081878478537354546204196694984121 : Int) * 230662923894873563986568146537480353772822281 + (-46918942549354867456959447128604613493650826 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082F00LogArgument.num = (230662923894873563986568146537480353772822281 : Int) ∧ q11EdgeS004G011082F00LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (6230564530081878478537354546204196694984121) (-46918942549354867456959447128604613493650826) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 230662923894873563986568146537480353772822281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (230662923894873563986568146537480353772822281 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 230662923894873563986568146537480353772822281 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (245045630431691963989168525115248656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230662923894873563986568146537480353772822281 : Int) * 1 * (245045630431691963989168525115248656200000000 : Int) = (230662923894873563986568146537480353772822281 : Int) * 30630703803961495498646065639406082025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082F00LogArgument / pow2z (3 : Int)) = N3.frac (230662923894873563986568146537480353772822281) (245045630431691963989168525115248656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (245045630431691963989168525115248656200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245045630431691963989168525115248656199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (230662923894873563986568146537480353772822281 : Int) * 3 ≤ (4 : Int) * 245045630431691963989168525115248656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288193750042147163996969660848553563481533157 rfl
  have hBridge42 : (q11EdgeS004G011082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (245045630431691963989168525115248656200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245045630431691963989168525115248656199999999 rfl
  have hInt45 : (2 : Int) * 245045630431691963989168525115248656200000000 ≤ (230662923894873563986568146537480353772822281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201897510821236763981367389381943748918466843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G011082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 230662923894873563986568146537480353772822281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G011082F00LogDown_exact : rdn (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK) = q11EdgeS004G011082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogArgument = N3.frac (230662923894873563986568146537480353772822281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245045630431691963989168525115248656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230662923894873563986568146537480353772822281 : Int) * 1 * (245045630431691963989168525115248656200000000 : Int) = (230662923894873563986568146537480353772822281 : Int) * 30630703803961495498646065639406082025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK) = N3.frac (230662923894873563986568146537480353772822281) (245045630431691963989168525115248656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (245045630431691963989168525115248656200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1034976899904 : Int) * 245045630431691963989168525115248656200000000 ≤ (230662923894873563986568146537480353772822281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10208117603189440984303458398260087071277056 rfl
  have hInt18 : (230662923894873563986568146537480353772822281 : Int) * 1099511627776 < ((1034976899904 : Int)+1) * 245045630431691963989168525115248656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234837512828502523004865066716988569128722943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK)) = N3.frac (1034976899904) 1099511627776 := root129_rdn_cert (1034976899904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F00LogDown = N3.frac (16171514061) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1034976899904 : Int) * 17179869184 = (16171514061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK)) = q11EdgeS004G011082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F00LogUp_exact : rup (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK) = q11EdgeS004G011082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogArgument = N3.frac (230662923894873563986568146537480353772822281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245045630431691963989168525115248656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230662923894873563986568146537480353772822281 : Int) * 1 * (245045630431691963989168525115248656200000000 : Int) = (230662923894873563986568146537480353772822281 : Int) * 30630703803961495498646065639406082025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK) = N3.frac (230662923894873563986568146537480353772822281) (245045630431691963989168525115248656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (245045630431691963989168525115248656200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1034976899905 : Int)-1) * 245045630431691963989168525115248656200000000 < (230662923894873563986568146537480353772822281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10208117603189440984303458398260087071277055 rfl
  have hInt18 : (230662923894873563986568146537480353772822281 : Int) * 1099511627776 ≤ (1034976899905 : Int) * 245045630431691963989168525115248656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234837512828502523004865066716988569128722944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK)) = N3.frac (1034976899905) 1099511627776 := root129_rup_cert (1034976899905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F00LogUp = N3.frac (1034976899905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1034976899905 : Int) * 1099511627776 = (1034976899905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082F00LogArgument / pow2z q11EdgeS004G011082F00LogK)) = q11EdgeS004G011082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F00LogY_exact : logCoordinate q11EdgeS004G011082F00LogDown = q11EdgeS004G011082F00LogY := by
  have hBridge1 : q11EdgeS004G011082F00LogDown = N3.frac (16171514061) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((16171514061 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-1008355123 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082F00LogDown - (1 : Rat)) = N3.frac (-1008355123) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((16171514061 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (33351383245 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082F00LogDown + (1 : Rat)) = N3.frac (33351383245) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1008355123 : Int) * 17179869184 * (33351383245 : Int) = (-1008355123 : Int) * 17179869184 * (33351383245 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082F00LogDown - (1 : Rat)) / (q11EdgeS004G011082F00LogDown + (1 : Rat))) = N3.frac (-1008355123) (33351383245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082F00LogDown = ((q11EdgeS004G011082F00LogDown - (1 : Rat)) / (q11EdgeS004G011082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082F00LogDown = N3.frac (-1008355123) (33351383245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt23 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1008355123 : Int) * 33351383245 = (-1008355123 : Int) * 33351383245 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082F00LogDown = q11EdgeS004G011082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082F00LogH0 : Rat := ((1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812 : Rat) / 1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125)
def q11EdgeS004G011082F00LogH1 : Rat := ((353802643842015409848420396596399303733625496323188748987777739477149084306039300129703 : Rat) / 1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125)
def q11EdgeS004G011082F00LogH2 : Rat := ((190866632824128638434840192786241725466167315241641213225967812832 : Rat) / 953710008502477383959898398707599785238394850928327894434804578125)
def q11EdgeS004G011082F00LogH3 : Rat := ((122574319916107828482998636856021586260703583 : Rat) / 857410185556263132655334254975094911894933125)
def q11EdgeS004G011082F00LogH4 : Rat := ((12244613428390257136436 : Rat) / 110119161671131806272475)
def q11EdgeS004G011082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F00LogP1 : Rat := ((1016780054080345129 : Rat) / 1112314764354866730025)
def q11EdgeS004G011082F00LogP2 : Rat := ((1033841678375629565212969271754026641 : Rat) / 1237244135001822702244349574278636236500625)
def q11EdgeS004G011082F00LogP3 : Rat := ((1051189597649287404615905885507649811365531940740581689 : Rat) / 1376204918473993339047472436807503297602301372190949342618765625)
def q11EdgeS004G011082F00LogP4 : Rat := ((1068828615946538684153470728807326146436306735025922779665253597337742881 : Rat) / 1530773049596408480323349017575450635792922762269985091834920091258732227545625390625)
def q11EdgeS004G011082F00LogP5 : Rat := ((1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649 : Rat) / 1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625)
def q11EdgeS004G011082F00LogP6 : Rat := ((1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721 : Rat) / 1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625)
theorem q11EdgeS004G011082F00LogH6_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 6 0 = q11EdgeS004G011082F00LogH6 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082F00LogH5_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 5 1 = q11EdgeS004G011082F00LogH5 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1016780054080345129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1112314764354866730025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH6)) = q11EdgeS004G011082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 5 0 q11EdgeS004G011082F00LogH6 q11EdgeS004G011082F00LogH5 q11EdgeS004G011082F00LogH6_exact hBridge32
theorem q11EdgeS004G011082F00LogH4_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 4 2 = q11EdgeS004G011082F00LogH4 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH4 = N3.frac (12244613428390257136436) (110119161671131806272475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12235462407903534030275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1016780054080345129 : Int) * (1 : Int) * (12235462407903534030275 : Int) = (1016780054080345129 : Int) * 1112314764354866730025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH5) = N3.frac (1016780054080345129) (12235462407903534030275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12235462407903534030275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110119161671131806272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12235462407903534030275 + (1016780054080345129 : Int) * 9) * (110119161671131806272475 : Int) = (12244613428390257136436 : Int) * 9 * 12235462407903534030275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH5)) = N3.frac (12244613428390257136436) (110119161671131806272475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110119161671131806272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110119161671131806272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12244613428390257136436 : Int) * 110119161671131806272475 = (12244613428390257136436 : Int) * 110119161671131806272475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH5)) = q11EdgeS004G011082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 4 1 q11EdgeS004G011082F00LogH5 q11EdgeS004G011082F00LogH4 q11EdgeS004G011082F00LogH5_exact hBridge32
theorem q11EdgeS004G011082F00LogH3_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 3 3 = q11EdgeS004G011082F00LogH3 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH3 = N3.frac (122574319916107828482998636856021586260703583) (857410185556263132655334254975094911894933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F00LogH4 = N3.frac (12244613428390257136436) (110119161671131806272475) := rfl
  have hInt19 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110119161671131806272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122487169365180447522190607853584987413561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1016780054080345129 : Int) * (12244613428390257136436 : Int) * (122487169365180447522190607853584987413561875 : Int) = (12450078703911565829718428919514121020244 : Int) * 1112314764354866730025 * 110119161671131806272475 := rfl
  have hBridge23 : ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH4) = N3.frac (12450078703911565829718428919514121020244) (122487169365180447522190607853584987413561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122487169365180447522190607853584987413561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (857410185556263132655334254975094911894933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122487169365180447522190607853584987413561875 + (12450078703911565829718428919514121020244 : Int) * 7) * (857410185556263132655334254975094911894933125 : Int) = (122574319916107828482998636856021586260703583 : Int) * 7 * 122487169365180447522190607853584987413561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH4)) = N3.frac (122574319916107828482998636856021586260703583) (857410185556263132655334254975094911894933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (857410185556263132655334254975094911894933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (857410185556263132655334254975094911894933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122574319916107828482998636856021586260703583 : Int) * 857410185556263132655334254975094911894933125 = (122574319916107828482998636856021586260703583 : Int) * 857410185556263132655334254975094911894933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH4)) = q11EdgeS004G011082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 3 2 q11EdgeS004G011082F00LogH4 q11EdgeS004G011082F00LogH3 q11EdgeS004G011082F00LogH4_exact hBridge32
theorem q11EdgeS004G011082F00LogH2_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 2 4 = q11EdgeS004G011082F00LogH2 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH2 = N3.frac (190866632824128638434840192786241725466167315241641213225967812832) (953710008502477383959898398707599785238394850928327894434804578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F00LogH3 = N3.frac (122574319916107828482998636856021586260703583) (857410185556263132655334254975094911894933125) := rfl
  have hInt19 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (857410185556263132655334254975094911894933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (953710008502477383959898398707599785238394850928327894434804578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1016780054080345129 : Int) * (122574319916107828482998636856021586260703583 : Int) * (953710008502477383959898398707599785238394850928327894434804578125 : Int) = (124631123633161642860513044721768418488345055975634339006897207 : Int) * 1112314764354866730025 * 857410185556263132655334254975094911894933125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH3) = N3.frac (124631123633161642860513044721768418488345055975634339006897207) (953710008502477383959898398707599785238394850928327894434804578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (953710008502477383959898398707599785238394850928327894434804578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (953710008502477383959898398707599785238394850928327894434804578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 953710008502477383959898398707599785238394850928327894434804578125 + (124631123633161642860513044721768418488345055975634339006897207 : Int) * 5) * (953710008502477383959898398707599785238394850928327894434804578125 : Int) = (190866632824128638434840192786241725466167315241641213225967812832 : Int) * 5 * 953710008502477383959898398707599785238394850928327894434804578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH3)) = N3.frac (190866632824128638434840192786241725466167315241641213225967812832) (953710008502477383959898398707599785238394850928327894434804578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (953710008502477383959898398707599785238394850928327894434804578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (953710008502477383959898398707599785238394850928327894434804578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190866632824128638434840192786241725466167315241641213225967812832 : Int) * 953710008502477383959898398707599785238394850928327894434804578125 = (190866632824128638434840192786241725466167315241641213225967812832 : Int) * 953710008502477383959898398707599785238394850928327894434804578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH3)) = q11EdgeS004G011082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 2 3 q11EdgeS004G011082F00LogH3 q11EdgeS004G011082F00LogH2 q11EdgeS004G011082F00LogH3_exact hBridge32
theorem q11EdgeS004G011082F00LogH1_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 1 5 = q11EdgeS004G011082F00LogH1 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH1 = N3.frac (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703) (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F00LogH2 = N3.frac (190866632824128638434840192786241725466167315241641213225967812832) (953710008502477383959898398707599785238394850928327894434804578125) := rfl
  have hInt19 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (953710008502477383959898398707599785238394850928327894434804578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1016780054080345129 : Int) * (190866632824128638434840192786241725466167315241641213225967812832 : Int) * (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) = (194069385245050893726773536470206865460338238822192773911198396381939742999834895328 : Int) * 1112314764354866730025 * 953710008502477383959898398707599785238394850928327894434804578125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH2) = N3.frac (194069385245050893726773536470206865460338238822192773911198396381939742999834895328) (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 + (194069385245050893726773536470206865460338238822192773911198396381939742999834895328 : Int) * 3) * (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) = (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703 : Int) * 3 * 1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH2)) = N3.frac (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703) (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703 : Int) * 1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 = (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703 : Int) * 1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH2)) = q11EdgeS004G011082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 1 4 q11EdgeS004G011082F00LogH2 q11EdgeS004G011082F00LogH1 q11EdgeS004G011082F00LogH2_exact hBridge32
theorem q11EdgeS004G011082F00LogH0_exact : hsum (q11EdgeS004G011082F00LogY ^ 2) 0 6 = q11EdgeS004G011082F00LogH0 := by
  have hBridge1 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt2 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge6 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge8 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F00LogH0 = N3.frac (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812) (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F00LogH1 = N3.frac (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703) (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125) := rfl
  have hInt19 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1016780054080345129 : Int) * (353802643842015409848420396596399303733625496323188748987777739477149084306039300129703 : Int) * (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) = (359739471339453514954536806390247507466606996761256979787760721014345199608365127842802226391952704266687 : Int) * 1112314764354866730025 * 1060825723370311076864080869179787290604495474253099668641599623242301433689118395703125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH1) = N3.frac (359739471339453514954536806390247507466606996761256979787760721014345199608365127842802226391952704266687) (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 + (359739471339453514954536806390247507466606996761256979787760721014345199608365127842802226391952704266687 : Int) * 1) * (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) = (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812 : Int) * 1 * 1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH1)) = N3.frac (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812) (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812 : Int) * 1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 = (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812 : Int) * 1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F00LogY ^ 2) * q11EdgeS004G011082F00LogH1)) = q11EdgeS004G011082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 0 5 q11EdgeS004G011082F00LogH1 q11EdgeS004G011082F00LogH0 q11EdgeS004G011082F00LogH1_exact hBridge32
theorem q11EdgeS004G011082F00LogP0_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F00LogP0 := by
  have hBridge1 : q11EdgeS004G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082F00LogP1_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F00LogP1 := by
  have hBridge1 : q11EdgeS004G011082F00LogP1 = N3.frac (1016780054080345129) (1112314764354866730025) := rfl
  have hBridge2 : q11EdgeS004G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt4 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge8 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge10 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1016780054080345129 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 1 * 1112314764354866730025 := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogP0 * (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016780054080345129 : Int) * 1112314764354866730025 = (1016780054080345129 : Int) * 1112314764354866730025 := rfl
  have hBridge19 : (q11EdgeS004G011082F00LogP0 * (q11EdgeS004G011082F00LogY ^ 2)) = q11EdgeS004G011082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 0 q11EdgeS004G011082F00LogP0 q11EdgeS004G011082F00LogP1 q11EdgeS004G011082F00LogP0_exact hBridge19
theorem q11EdgeS004G011082F00LogP2_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F00LogP2 := by
  have hBridge1 : q11EdgeS004G011082F00LogP2 = N3.frac (1033841678375629565212969271754026641) (1237244135001822702244349574278636236500625) := rfl
  have hBridge2 : q11EdgeS004G011082F00LogP1 = N3.frac (1016780054080345129) (1112314764354866730025) := rfl
  have hBridge3 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt4 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge8 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge10 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge9.trans hBridge8
  have hInt11 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1237244135001822702244349574278636236500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016780054080345129 : Int) * (1016780054080345129 : Int) * (1237244135001822702244349574278636236500625 : Int) = (1033841678375629565212969271754026641 : Int) * 1112314764354866730025 * 1112314764354866730025 := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogP1 * (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1033841678375629565212969271754026641) (1237244135001822702244349574278636236500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1237244135001822702244349574278636236500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237244135001822702244349574278636236500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033841678375629565212969271754026641 : Int) * 1237244135001822702244349574278636236500625 = (1033841678375629565212969271754026641 : Int) * 1237244135001822702244349574278636236500625 := rfl
  have hBridge19 : (q11EdgeS004G011082F00LogP1 * (q11EdgeS004G011082F00LogY ^ 2)) = q11EdgeS004G011082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 1 q11EdgeS004G011082F00LogP1 q11EdgeS004G011082F00LogP2 q11EdgeS004G011082F00LogP1_exact hBridge19
theorem q11EdgeS004G011082F00LogP3_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F00LogP3 := by
  have hBridge1 : q11EdgeS004G011082F00LogP3 = N3.frac (1051189597649287404615905885507649811365531940740581689) (1376204918473993339047472436807503297602301372190949342618765625) := rfl
  have hBridge2 : q11EdgeS004G011082F00LogP2 = N3.frac (1033841678375629565212969271754026641) (1237244135001822702244349574278636236500625) := rfl
  have hBridge3 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt4 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge8 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge10 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge9.trans hBridge8
  have hInt11 : (1237244135001822702244349574278636236500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1376204918473993339047472436807503297602301372190949342618765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1033841678375629565212969271754026641 : Int) * (1016780054080345129 : Int) * (1376204918473993339047472436807503297602301372190949342618765625 : Int) = (1051189597649287404615905885507649811365531940740581689 : Int) * 1237244135001822702244349574278636236500625 * 1112314764354866730025 := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogP2 * (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1051189597649287404615905885507649811365531940740581689) (1376204918473993339047472436807503297602301372190949342618765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1376204918473993339047472436807503297602301372190949342618765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1376204918473993339047472436807503297602301372190949342618765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1051189597649287404615905885507649811365531940740581689 : Int) * 1376204918473993339047472436807503297602301372190949342618765625 = (1051189597649287404615905885507649811365531940740581689 : Int) * 1376204918473993339047472436807503297602301372190949342618765625 := rfl
  have hBridge19 : (q11EdgeS004G011082F00LogP2 * (q11EdgeS004G011082F00LogY ^ 2)) = q11EdgeS004G011082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 2 q11EdgeS004G011082F00LogP2 q11EdgeS004G011082F00LogP3 q11EdgeS004G011082F00LogP2_exact hBridge19
theorem q11EdgeS004G011082F00LogP4_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F00LogP4 := by
  have hBridge1 : q11EdgeS004G011082F00LogP4 = N3.frac (1068828615946538684153470728807326146436306735025922779665253597337742881) (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625) := rfl
  have hBridge2 : q11EdgeS004G011082F00LogP3 = N3.frac (1051189597649287404615905885507649811365531940740581689) (1376204918473993339047472436807503297602301372190949342618765625) := rfl
  have hBridge3 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt4 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge8 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge10 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge9.trans hBridge8
  have hInt11 : (1376204918473993339047472436807503297602301372190949342618765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1051189597649287404615905885507649811365531940740581689 : Int) * (1016780054080345129 : Int) * (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 : Int) = (1068828615946538684153470728807326146436306735025922779665253597337742881 : Int) * 1376204918473993339047472436807503297602301372190949342618765625 * 1112314764354866730025 := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogP3 * (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1068828615946538684153470728807326146436306735025922779665253597337742881) (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068828615946538684153470728807326146436306735025922779665253597337742881 : Int) * 1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 = (1068828615946538684153470728807326146436306735025922779665253597337742881 : Int) * 1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 := rfl
  have hBridge19 : (q11EdgeS004G011082F00LogP3 * (q11EdgeS004G011082F00LogY ^ 2)) = q11EdgeS004G011082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 3 q11EdgeS004G011082F00LogP3 q11EdgeS004G011082F00LogP4 q11EdgeS004G011082F00LogP3_exact hBridge19
theorem q11EdgeS004G011082F00LogP5_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F00LogP5 := by
  have hBridge1 : q11EdgeS004G011082F00LogP5 = N3.frac (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649) (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625) := rfl
  have hBridge2 : q11EdgeS004G011082F00LogP4 = N3.frac (1068828615946538684153470728807326146436306735025922779665253597337742881) (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625) := rfl
  have hBridge3 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt4 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge8 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge10 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge9.trans hBridge8
  have hInt11 : (1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1068828615946538684153470728807326146436306735025922779665253597337742881 : Int) * (1016780054080345129 : Int) * (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 : Int) = (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649 : Int) * 1530773049596408480323349017575450635792922762269985091834920091258732227545625390625 * 1112314764354866730025 := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogP4 * (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649) (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649 : Int) * 1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 = (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649 : Int) * 1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 := rfl
  have hBridge19 : (q11EdgeS004G011082F00LogP4 * (q11EdgeS004G011082F00LogY ^ 2)) = q11EdgeS004G011082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 4 q11EdgeS004G011082F00LogP4 q11EdgeS004G011082F00LogP5 q11EdgeS004G011082F00LogP4_exact hBridge19
theorem q11EdgeS004G011082F00LogP6_exact : (q11EdgeS004G011082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F00LogP6 := by
  have hBridge1 : q11EdgeS004G011082F00LogP6 = N3.frac (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721) (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625) := rfl
  have hBridge2 : q11EdgeS004G011082F00LogP5 = N3.frac (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649) (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625) := rfl
  have hBridge3 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hInt4 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge8 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge10 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge9.trans hBridge8
  have hInt11 : (1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1086763617924742037413771019605933296272868504980719410217093238701007839877110582342776649 : Int) * (1016780054080345129 : Int) * (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 : Int) = (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721 : Int) * 1702701463942609820559139229570595646669451256024208295392017524012272620513767497421655001364707041015625 * 1112314764354866730025 := rfl
  have hBridge15 : (q11EdgeS004G011082F00LogP5 * (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721) (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721 : Int) * 1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 = (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721 : Int) * 1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 := rfl
  have hBridge19 : (q11EdgeS004G011082F00LogP5 * (q11EdgeS004G011082F00LogY ^ 2)) = q11EdgeS004G011082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00LogY ^ 2) 5 q11EdgeS004G011082F00LogP5 q11EdgeS004G011082F00LogP6 q11EdgeS004G011082F00LogP5_exact hBridge19
def q11EdgeS004G011082F00LogPositive : QI := ⟨((2219863995699 : Rat) / 1099511627776), ((2219863995701 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F00LogPositive_exact : logPos q11EdgeS004G011082F00LogArgument q11EdgeS004G011082F00LogK = q11EdgeS004G011082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082F00LogArgument q11EdgeS004G011082F00LogK q11EdgeS004G011082F00LogDown q11EdgeS004G011082F00LogUp q11EdgeS004G011082F00LogY q11EdgeS004G011082F00LogH0 q11EdgeS004G011082F00LogP6 q11EdgeS004G011082F00LogPositive
    q11EdgeS004G011082F00LogDown_exact q11EdgeS004G011082F00LogUp_exact q11EdgeS004G011082F00LogY_exact q11EdgeS004G011082F00LogH0_exact q11EdgeS004G011082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F00LogDown = N3.frac (16171514061) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G011082F00LogUp = N3.frac (1034976899905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082F00LogY = N3.frac (-1008355123) (33351383245) := rfl
  have hBridge7 : q11EdgeS004G011082F00LogH0 = N3.frac (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812) (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125) := rfl
  have hBridge8 : q11EdgeS004G011082F00LogP6 = N3.frac (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721) (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (16171514061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16171514060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (33351383245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33351383244 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1008355123 : Int) * 1 < (0 : Int) * 33351383245 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008355122 rfl
  have hBridge16 : q11EdgeS004G011082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082F00LogY) = N3.frac (1008355123) (33351383245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1008355123) (33351383245))
  have hInt18 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1008355123 : Int) * (1180331853983568059162438022898813030649396327421537605686455904861519271215649240841049718172133932128094812 : Int) * (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) = (-1190193671804418810275611469560009430074474803612892825231091743380713562693526349773133312016577446303498695909921876 : Int) * 33351383245 * 1179972114512228605647483486092422783141929720424776348706668144140504926016040875713206915945741979423828125 := rfl
  have hBridge22 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0) = N3.frac (-1190193671804418810275611469560009430074474803612892825231091743380713562693526349773133312016577446303498695909921876) (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1190193671804418810275611469560009430074474803612892825231091743380713562693526349773133312016577446303498695909921876 : Int) * (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) = (-2380387343608837620551222939120018860148949607225785650462183486761427125387052699546266624033154892606997391819843752 : Int) * 1 * 39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) = N3.frac (-2380387343608837620551222939120018860148949607225785650462183486761427125387052699546266624033154892606997391819843752) (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63165518037031914862036269736667056023008534960285935647711205484750355196880804654511316305340756512858331046601793013376149229736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1008355123 : Int) * (1104999570206070739812314228946288174651425477083633990112097258496141915553132118603397681565754558082092721 : Int) * (63165518037031914862036269736667056023008534960285935647711205484750355196880804654511316305340756512858331046601793013376149229736328125 : Int) = (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * 33351383245 * 1893939977632010652817415691469232673590973121879159277662254139730819887224164955455997198635554119214413742274808398681640625 := rfl
  have hBridge32 : ((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) = N3.frac (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683) (63165518037031914862036269736667056023008534960285935647711205484750355196880804654511316305340756512858331046601793013376149229736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (33351383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1008355123 : Int) * (-1008355123 : Int) * (1112314764354866730025 : Int) = (1016780054080345129 : Int) * 33351383245 * 33351383245 := rfl
  have hBridge37 : (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) = N3.frac (1016780054080345129) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082F00LogY ^ 2) = (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogY) := pow_two q11EdgeS004G011082F00LogY
  have hBridge39 : (q11EdgeS004G011082F00LogY ^ 2) = N3.frac (1016780054080345129) (1112314764354866730025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1112314764354866730025 - (1016780054080345129 : Int) * 1) * (1112314764354866730025 : Int) = (1111297984300786384896 : Int) * 1 * 1112314764354866730025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2)) = N3.frac (1111297984300786384896) (1112314764354866730025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (63165518037031914862036269736667056023008534960285935647711205484750355196880804654511316305340756512858331046601793013376149229736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1112314764354866730025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (63107777691489566025178562721662481713803744023481493617123129300969494229544830008263079490672594799783249675650898733092044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1111297984300786384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * 1112314764354866730025 * (63107777691489566025178562721662481713803744023481493617123129300969494229544830008263079490672594799783249675650898733092044800000000000 : Int) = (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * 63165518037031914862036269736667056023008534960285935647711205484750355196880804654511316305340756512858331046601793013376149229736328125 * (1111297984300786384896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))) = N3.frac (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683) (63107777691489566025178562721662481713803744023481493617123129300969494229544830008263079490672594799783249675650898733092044800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (63107777691489566025178562721662481713803744023481493617123129300969494229544830008263079490672594799783249675650898733092044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * (31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 : Int) = (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * 1 * 63107777691489566025178562721662481713803744023481493617123129300969494229544830008263079490672594799783249675650898733092044800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2)))) = N3.frac (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683) (31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G011082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G011082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1034976899905 : Int) * 17179869184 - (16171514061 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS004G011082F00LogUp - q11EdgeS004G011082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1034976899904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (16171514061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (1034976899904 : Int) = (1 : Int) * 1099511627776 * (16171514061 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082F00LogUp - q11EdgeS004G011082F00LogDown) / q11EdgeS004G011082F00LogDown) = N3.frac (1) (1034976899904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1457789664673408975181624798870403327588866486942422502555544286852395316702485573190877136234536939874993067507535760734426234880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2380387343608837620551222939120018860148949607225785650462183486761427125387052699546266624033154892606997391819843752 : Int) * 31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 - (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * 39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625) * (1457789664673408975181624798870403327588866486942422502555544286852395316702485573190877136234536939874993067507535760734426234880000000000 : Int) = (-88177321893586821252751712667920693876490263427301133214905875284766622754026159359750696913452517040957505413005065845836701762553909681 : Int) * 39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 * 31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) = N3.frac (-88177321893586821252751712667920693876490263427301133214905875284766622754026159359750696913452517040957505413005065845836701762553909681) (1457789664673408975181624798870403327588866486942422502555544286852395316702485573190877136234536939874993067507535760734426234880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1457789664673408975181624798870403327588866486942422502555544286852395316702485573190877136234536939874993067507535760734426234880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-88177321893586821252751712667920693876490263427301133214905875284766622754026159359750696913452517040957505413005065845836701762553909681 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1457789664673408975181624798870403327588866486942422502555544286852395316702485573190877136234536939874993067507535760734426234880000000000) * (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 : Int) = (143711477825186415512701070672759784052484956107697391582796813841640781449697825421864968088325960573780343438195654957008855502129264515650964531 : Int) * 1457789664673408975181624798870403327588866486942422502555544286852395316702485573190877136234536939874993067507535760734426234880000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogK : Rat) * L2.lo)) = N3.frac (143711477825186415512701070672759784052484956107697391582796813841640781449697825421864968088325960573780343438195654957008855502129264515650964531) (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2380387343608837620551222939120018860148949607225785650462183486761427125387052699546266624033154892606997391819843752 : Int) * 31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 + (1114231977530089596190147111243784572744083619070001433386464614878839976283034150489579657413151270002679249781359683 : Int) * 39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625) * (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 : Int) = (-440886609467934105748983389720702075942603351741877193466762744413492451545584144724729415524500807678601725340149442487945695413781374859 : Int) * 39353702209510362466001193114477019731136023334742420199127849362262880915371350263496576561690942381648996081884765625 * 31553888845744783012589281360831240856901872011740746808561564650484747114772415004131539745336297399891624837825449366546022400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) = N3.frac (-440886609467934105748983389720702075942603351741877193466762744413492451545584144724729415524500807678601725340149442487945695413781374859) (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1034976899904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-440886609467934105748983389720702075942603351741877193466762744413492451545584144724729415524500807678601725340149442487945695413781374859 : Int) * 1034976899904 + (1 : Int) * 7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000) * (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 : Int) = (-440886609460891486417051308597177866095784219079844862918837262941028121515011914304468478312955858556084111840624326291157061813781374859 : Int) * 7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 * 1034976899904 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogUp - q11EdgeS004G011082F00LogDown) / q11EdgeS004G011082F00LogDown)) = N3.frac (-440886609460891486417051308597177866095784219079844862918837262941028121515011914304468478312955858556084111840624326291157061813781374859) (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-440886609460891486417051308597177866095784219079844862918837262941028121515011914304468478312955858556084111840624326291157061813781374859 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000) * (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 : Int) = (143711477825255191097355114615264927977430185307304001476053895001669505373462005566367613947748265361344470120499551998377520961226932581637452749 : Int) * 7288948323367044875908123994352016637944332434712112512777721434261976583512427865954385681172684699374965337537678803672131174400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogUp - q11EdgeS004G011082F00LogDown) / q11EdgeS004G011082F00LogDown)) + ((q11EdgeS004G011082F00LogK : Rat) * L2.hi)) = N3.frac (143711477825255191097355114615264927977430185307304001476053895001669505373462005566367613947748265361344470120499551998377520961226932581637452749) (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2219863995699 : Int) * 71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 ≤ (143711477825186415512701070672759784052484956107697391582796813841640781449697825421864968088325960573780343438195654957008855502129264515650964531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60801047934021433945104469902647719726319747195753751533156453384119466535367891409832275527985667844857230584108775551852917569068239744250413056 rfl
  have hInt115 : (143711477825186415512701070672759784052484956107697391582796813841640781449697825421864968088325960573780343438195654957008855502129264515650964531 : Int) * 1099511627776 < ((2219863995699 : Int)+1) * 71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10380088036359863671185803479696192753605374236981722224438482497345148537995661968628522139716331172476415290282619015257738430931760255749586943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogK : Rat) * L2.lo))) = N3.frac (2219863995699) 1099511627776 := root129_rdn_cert (2219863995699 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2219863995701 : Int)-1) * 71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 < (143711477825255191097355114615264927977430185307304001476053895001669505373462005566367613947748265361344470120499551998377520961226932581637452749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65239466997854077373677548689990336151263888347137190477286105836722291306207384863656281836514479271355834573289150838005624967605679539275956223 rfl
  have hInt119 : (143711477825255191097355114615264927977430185307304001476053895001669505373462005566367613947748265361344470120499551998377520961226932581637452749 : Int) * 1099511627776 ≤ (2219863995701 : Int) * 71181135970381297616290273382343912479925121432735473757594935881464615073363553378460797667701999017333645874391394567110656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5941668972527220242612724692353576328661233085598283280308830044742323767156168514804515831187519745977811301102243729105031032394320460724043776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogUp - q11EdgeS004G011082F00LogDown) / q11EdgeS004G011082F00LogDown)) + ((q11EdgeS004G011082F00LogK : Rat) * L2.hi))) = N3.frac (2219863995701) 1099511627776 := root129_rup_cert (2219863995701 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082F00LogPositive.lo = N3.frac (2219863995699) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G011082F00LogPositive.hi = N3.frac (2219863995701) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2219863995699 : Int) * 1099511627776 = (2219863995699 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogK : Rat) * L2.lo))) = q11EdgeS004G011082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2219863995701 : Int) * 1099511627776 = (2219863995701 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082F00LogY * q11EdgeS004G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F00LogY) * q11EdgeS004G011082F00LogP6) / ((1 : Rat) - (q11EdgeS004G011082F00LogY ^ 2))))) + ((q11EdgeS004G011082F00LogUp - q11EdgeS004G011082F00LogDown) / q11EdgeS004G011082F00LogDown)) + ((q11EdgeS004G011082F00LogK : Rat) * L2.hi))) = q11EdgeS004G011082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082F00LogValue : QI := ⟨((2219863995699 : Rat) / 1099511627776), ((2219863995701 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F00LogValue_exact : logI q11EdgeS004G011082F00LogArgument = q11EdgeS004G011082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082F00LogArgument q11EdgeS004G011082F00LogK q11EdgeS004G011082F00LogPositive q11EdgeS004G011082F00LogValue q11EdgeS004G011082F00LogK_exact q11EdgeS004G011082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F00LogArgument = N3.frac (230662923894873563986568146537480353772822281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (230662923894873563986568146537480353772822281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230662923894873563986568146537480353772822280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F00LogPositive.lo = N3.frac (2219863995699) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082F00LogPositive.hi = N3.frac (2219863995701) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082F00LogValue.lo = N3.frac (2219863995699) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082F00LogValue.hi = N3.frac (2219863995701) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2219863995699 : Int) * 1099511627776 = (2219863995699 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082F00LogPositive.lo = q11EdgeS004G011082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2219863995701 : Int) * 1099511627776 = (2219863995701 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082F00LogPositive.hi = q11EdgeS004G011082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082F00AtanMagnitude : Rat := ((4906322842776378674303 : Rat) / 1247882177350000000000)
def q11EdgeS004G011082F00AtanReduced : Rat := ((1247882177350000000000 : Rat) / 4906322842776378674303)
def q11EdgeS004G011082F00AtanRatio : Rat := ((85205866623621325697 : Rat) / 20873173548455514697212)
def q11EdgeS004G011082F00AtanDown : Rat := ((4488289281 : Rat) / 1099511627776)
def q11EdgeS004G011082F00AtanUp : Rat := ((2244144641 : Rat) / 549755813888)
def q11EdgeS004G011082F00AtanIndex : Nat := 1
theorem q11EdgeS004G011082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082F00AtanArgument = q11EdgeS004G011082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082F00AtanArgument = N3.frac (4906322842776378674303) (1247882177350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (0 : Int) * 1247882177350000000000 ≤ (4906322842776378674303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4906322842776378674303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082F00AtanMagnitude = N3.frac (4906322842776378674303) (1247882177350000000000) := rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4906322842776378674303 : Int) * 1247882177350000000000 = (4906322842776378674303 : Int) * 1247882177350000000000 := rfl
  have hBridge11 : q11EdgeS004G011082F00AtanArgument = q11EdgeS004G011082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082F00AtanMagnitude = q11EdgeS004G011082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G011082F00AtanMagnitude = N3.frac (4906322842776378674303) (1247882177350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (1 : Int) * 1247882177350000000000 < (4906322842776378674303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3658440665426378674302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1247882177350000000000 * (4906322842776378674303 : Int) = (1247882177350000000000 : Int) * 1 * (4906322842776378674303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082F00AtanMagnitude) = N3.frac (1247882177350000000000) (4906322842776378674303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082F00AtanReduced = N3.frac (1247882177350000000000) (4906322842776378674303) := rfl
  have hInt14 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1247882177350000000000 : Int) * 4906322842776378674303 = (1247882177350000000000 : Int) * 4906322842776378674303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082F00AtanMagnitude) = q11EdgeS004G011082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082F00AtanIndex_exact : atIdx q11EdgeS004G011082F00AtanReduced = q11EdgeS004G011082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G011082F00AtanReduced = N3.frac (1247882177350000000000) (4906322842776378674303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4906322842776378674303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4906322842776378674302 rfl
  have hInt12 : (1 : Int) * 4906322842776378674303 ≤ (1247882177350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076734576023621325697 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4906322842776378674303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4906322842776378674302 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1247882177350000000000 : Int) * 8 < (3 : Int) * 4906322842776378674303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735911109529136022908 rfl
  have hBridge25 : q11EdgeS004G011082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G011082F00AtanIndex]
theorem q11EdgeS004G011082F00AtanRatio_exact : (q11EdgeS004G011082F00AtanReduced - (q11EdgeS004G011082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082F00AtanReduced * ((q11EdgeS004G011082F00AtanIndex : Rat) / 4)) = q11EdgeS004G011082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G011082F00AtanReduced = N3.frac (1247882177350000000000) (4906322842776378674303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G011082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G011082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19625291371105514697212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1247882177350000000000 : Int) * 4 - (1 : Int) * 4906322842776378674303) * (19625291371105514697212 : Int) = (85205866623621325697 : Int) * 4906322842776378674303 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082F00AtanReduced - ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (85205866623621325697) (19625291371105514697212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247882177350000000000 : Int) * (1 : Int) * (4906322842776378674303 : Int) = (311970544337500000000 : Int) * 4906322842776378674303 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082F00AtanReduced * ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (311970544337500000000) (4906322842776378674303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4906322842776378674303 + (311970544337500000000 : Int) * 1) * (4906322842776378674303 : Int) = (5218293387113878674303 : Int) * 1 * 4906322842776378674303 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082F00AtanReduced * ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5218293387113878674303) (4906322842776378674303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19625291371105514697212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4906322842776378674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20873173548455514697212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5218293387113878674303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (85205866623621325697 : Int) * 4906322842776378674303 * (20873173548455514697212 : Int) = (85205866623621325697 : Int) * 19625291371105514697212 * (5218293387113878674303 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F00AtanReduced - ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F00AtanReduced * ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (85205866623621325697) (20873173548455514697212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082F00AtanRatio = N3.frac (85205866623621325697) (20873173548455514697212) := rfl
  have hInt35 : (20873173548455514697212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20873173548455514697212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (85205866623621325697 : Int) * 20873173548455514697212 = (85205866623621325697 : Int) * 20873173548455514697212 := rfl
  have hBridge38 : ((q11EdgeS004G011082F00AtanReduced - ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F00AtanReduced * ((q11EdgeS004G011082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082F00AtanDown_exact : rdn q11EdgeS004G011082F00AtanRatio = q11EdgeS004G011082F00AtanDown := by
  have hBridge1 : q11EdgeS004G011082F00AtanRatio = N3.frac (85205866623621325697) (20873173548455514697212) := rfl
  have hInt2 : 0 < (20873173548455514697212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4488289281 : Int) * 20873173548455514697212 ≤ (85205866623621325697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9417012228100947575300 rfl
  have hInt4 : (85205866623621325697 : Int) * 1099511627776 < ((4488289281 : Int)+1) * 20873173548455514697212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11456161320354567121911 rfl
  have hBridge5 : (rdn q11EdgeS004G011082F00AtanRatio) = N3.frac (4488289281) 1099511627776 := root129_rdn_cert (4488289281 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4488289281 : Int) * 1099511627776 = (4488289281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082F00AtanRatio) = q11EdgeS004G011082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082F00AtanUp_exact : rup q11EdgeS004G011082F00AtanRatio = q11EdgeS004G011082F00AtanUp := by
  have hBridge1 : q11EdgeS004G011082F00AtanRatio = N3.frac (85205866623621325697) (20873173548455514697212) := rfl
  have hInt2 : 0 < (20873173548455514697212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4488289282 : Int)-1) * 20873173548455514697212 < (85205866623621325697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9417012228100947575299 rfl
  have hInt4 : (85205866623621325697 : Int) * 1099511627776 ≤ (4488289282 : Int) * 20873173548455514697212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456161320354567121912 rfl
  have hBridge5 : (rup q11EdgeS004G011082F00AtanRatio) = N3.frac (4488289282) 1099511627776 := root129_rup_cert (4488289282 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F00AtanUp = N3.frac (2244144641) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4488289282 : Int) * 549755813888 = (2244144641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082F00AtanRatio) = q11EdgeS004G011082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082F00AtanH0 : Rat := ((142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G011082F00AtanH1 : Rat := ((117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G011082F00AtanH2 : Rat := ((19435086388927266630846126090956127102046721957985582347101463279650748411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G011082F00AtanH3 : Rat := ((16076309655782978307015555960455379443569318432775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G011082F00AtanH4 : Rat := ((13298002713094891466295287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F00AtanP1 : Rat := ((20144740669939496961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082F00AtanP2 : Rat := ((405810576659114412839199868357728235521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082F00AtanP3 : Rat := ((8174948827916462065358780869339101884543184841684871751681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082F00AtanP4 : Rat := ((164682224128402975482786797127110938886900662466071257490161712944968046141441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082F00AtanP5 : Rat := ((3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082F00AtanP6 : Rat := ((66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082F00AtanH6_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 6 0 = q11EdgeS004G011082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082F00AtanH5_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 5 1 = q11EdgeS004G011082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20144740669939496961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH6)) = q11EdgeS004G011082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F00AtanDown ^ 2) 5 0 q11EdgeS004G011082F00AtanH6 q11EdgeS004G011082F00AtanH5 q11EdgeS004G011082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a14bc4323aa9938 : q11EdgeS004G011082F00AtanH4 = N3.frac (13298002713094891466295287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanH4_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 4 2 = q11EdgeS004G011082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH4 = N3.frac (13298002713094891466295287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a14bc4323aa9938
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20144740669939496961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-20144740669939496961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH5) = N3.frac (-20144740669939496961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-20144740669939496961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298002713094891466295287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH5)) = N3.frac (13298002713094891466295287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298002713094891466295287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298002713094891466295287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH5)) = q11EdgeS004G011082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F00AtanDown ^ 2) 4 1 q11EdgeS004G011082F00AtanH5 q11EdgeS004G011082F00AtanH4 q11EdgeS004G011082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19777c41c0e22ed6 : q11EdgeS004G011082F00AtanH3 = N3.frac (16076309655782978307015555960455379443569318432775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanH3_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 3 3 = q11EdgeS004G011082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH3 = N3.frac (16076309655782978307015555960455379443569318432775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19777c41c0e22ed6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F00AtanH4 = N3.frac (13298002713094891466295287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a14bc4323aa9938
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20144740669939496961 : Int) * (13298002713094891466295287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-29764979564827603568171346247681806562791423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH4) = N3.frac (-29764979564827603568171346247681806562791423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-29764979564827603568171346247681806562791423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076309655782978307015555960455379443569318432775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH4)) = N3.frac (16076309655782978307015555960455379443569318432775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076309655782978307015555960455379443569318432775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076309655782978307015555960455379443569318432775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH4)) = q11EdgeS004G011082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F00AtanDown ^ 2) 3 2 q11EdgeS004G011082F00AtanH4 q11EdgeS004G011082F00AtanH3 q11EdgeS004G011082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_89b3a81ceb9e03cb : q11EdgeS004G011082F00AtanH2 = N3.frac (19435086388927266630846126090956127102046721957985582347101463279650748411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanH2_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 2 4 = q11EdgeS004G011082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH2 = N3.frac (19435086388927266630846126090956127102046721957985582347101463279650748411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89b3a81ceb9e03cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F00AtanH3 = N3.frac (16076309655782978307015555960455379443569318432775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19777c41c0e22ed6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20144740669939496961 : Int) * (16076309655782978307015555960455379443569318432775 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-46264726992198914029283443195314411120181529245238447240986913613825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH3) = N3.frac (-46264726992198914029283443195314411120181529245238447240986913613825) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-46264726992198914029283443195314411120181529245238447240986913613825 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19435086388927266630846126090956127102046721957985582347101463279650748411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH3)) = N3.frac (19435086388927266630846126090956127102046721957985582347101463279650748411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19435086388927266630846126090956127102046721957985582347101463279650748411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19435086388927266630846126090956127102046721957985582347101463279650748411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH3)) = q11EdgeS004G011082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F00AtanDown ^ 2) 2 3 q11EdgeS004G011082F00AtanH3 q11EdgeS004G011082F00AtanH2 q11EdgeS004G011082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed2600ef1f9cf201 : q11EdgeS004G011082F00AtanH1 = N3.frac (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanH1_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 1 5 = q11EdgeS004G011082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH1 = N3.frac (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed2600ef1f9cf201
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F00AtanH2 = N3.frac (19435086388927266630846126090956127102046721957985582347101463279650748411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89b3a81ceb9e03cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-20144740669939496961 : Int) * (19435086388927266630846126090956127102046721957985582347101463279650748411 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-391514775202810663980582197195302531048409803961870102182842745895907623541243798232510078971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH2) = N3.frac (-391514775202810663980582197195302531048409803961870102182842745895907623541243798232510078971) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-391514775202810663980582197195302531048409803961870102182842745895907623541243798232510078971 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH2)) = N3.frac (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH2)) = q11EdgeS004G011082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F00AtanDown ^ 2) 1 4 q11EdgeS004G011082F00AtanH2 q11EdgeS004G011082F00AtanH1 q11EdgeS004G011082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4f5bd81f67eabf1 : q11EdgeS004G011082F00AtanH0 = N3.frac (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanH0_exact : hsum (-q11EdgeS004G011082F00AtanDown ^ 2) 0 6 = q11EdgeS004G011082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge8 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (-20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F00AtanH0 = N3.frac (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4f5bd81f67eabf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F00AtanH1 = N3.frac (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed2600ef1f9cf201
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-20144740669939496961 : Int) * (117478112431324446099734252092733780395555603500204016736780739901984397195064606519868217251274767 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-788855369774342122830820218846833726024398383181688157716515425281204934013371094692483984868786389035486513324161029 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH1) = N3.frac (-788855369774342122830820218846833726024398383181688157716515425281204934013371094692483984868786389035486513324161029) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-788855369774342122830820218846833726024398383181688157716515425281204934013371094692483984868786389035486513324161029 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH1)) = N3.frac (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F00AtanDown ^ 2)) * q11EdgeS004G011082F00AtanH1)) = q11EdgeS004G011082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F00AtanDown ^ 2) 0 5 q11EdgeS004G011082F00AtanH1 q11EdgeS004G011082F00AtanH0 q11EdgeS004G011082F00AtanH1_exact hBridge33
theorem q11EdgeS004G011082F00AtanP0_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2d80650d85ce771 : q11EdgeS004G011082F00AtanP1 = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanP1_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP1 = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2d80650d85ce771
  have hBridge2 : q11EdgeS004G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge10 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20144740669939496961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00AtanP0 * (q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20144740669939496961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (20144740669939496961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F00AtanP0 * (q11EdgeS004G011082F00AtanDown ^ 2)) = q11EdgeS004G011082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00AtanDown ^ 2) 0 q11EdgeS004G011082F00AtanP0 q11EdgeS004G011082F00AtanP1 q11EdgeS004G011082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9650ea587d8dfd31 : q11EdgeS004G011082F00AtanP2 = N3.frac (405810576659114412839199868357728235521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanP2_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP2 = N3.frac (405810576659114412839199868357728235521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9650ea587d8dfd31
  have hBridge2 : q11EdgeS004G011082F00AtanP1 = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2d80650d85ce771
  have hBridge3 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge10 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20144740669939496961 : Int) * (20144740669939496961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (405810576659114412839199868357728235521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00AtanP1 * (q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (405810576659114412839199868357728235521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405810576659114412839199868357728235521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (405810576659114412839199868357728235521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F00AtanP1 * (q11EdgeS004G011082F00AtanDown ^ 2)) = q11EdgeS004G011082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00AtanDown ^ 2) 1 q11EdgeS004G011082F00AtanP1 q11EdgeS004G011082F00AtanP2 q11EdgeS004G011082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e05a1a3d21fe9b6 : q11EdgeS004G011082F00AtanP3 = N3.frac (8174948827916462065358780869339101884543184841684871751681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanP3_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP3 = N3.frac (8174948827916462065358780869339101884543184841684871751681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e05a1a3d21fe9b6
  have hBridge2 : q11EdgeS004G011082F00AtanP2 = N3.frac (405810576659114412839199868357728235521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9650ea587d8dfd31
  have hBridge3 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge10 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405810576659114412839199868357728235521 : Int) * (20144740669939496961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8174948827916462065358780869339101884543184841684871751681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00AtanP2 * (q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (8174948827916462065358780869339101884543184841684871751681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8174948827916462065358780869339101884543184841684871751681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8174948827916462065358780869339101884543184841684871751681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F00AtanP2 * (q11EdgeS004G011082F00AtanDown ^ 2)) = q11EdgeS004G011082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00AtanDown ^ 2) 2 q11EdgeS004G011082F00AtanP2 q11EdgeS004G011082F00AtanP3 q11EdgeS004G011082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0eaa2f54bdfc3148 : q11EdgeS004G011082F00AtanP4 = N3.frac (164682224128402975482786797127110938886900662466071257490161712944968046141441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanP4_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP4 = N3.frac (164682224128402975482786797127110938886900662466071257490161712944968046141441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0eaa2f54bdfc3148
  have hBridge2 : q11EdgeS004G011082F00AtanP3 = N3.frac (8174948827916462065358780869339101884543184841684871751681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e05a1a3d21fe9b6
  have hBridge3 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge10 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8174948827916462065358780869339101884543184841684871751681 : Int) * (20144740669939496961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (164682224128402975482786797127110938886900662466071257490161712944968046141441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00AtanP3 * (q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (164682224128402975482786797127110938886900662466071257490161712944968046141441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164682224128402975482786797127110938886900662466071257490161712944968046141441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (164682224128402975482786797127110938886900662466071257490161712944968046141441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F00AtanP3 * (q11EdgeS004G011082F00AtanDown ^ 2)) = q11EdgeS004G011082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00AtanDown ^ 2) 3 q11EdgeS004G011082F00AtanP3 q11EdgeS004G011082F00AtanP4 q11EdgeS004G011082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1c09d756234ca54 : q11EdgeS004G011082F00AtanP5 = N3.frac (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanP5_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP5 = N3.frac (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1c09d756234ca54
  have hBridge2 : q11EdgeS004G011082F00AtanP4 = N3.frac (164682224128402975482786797127110938886900662466071257490161712944968046141441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0eaa2f54bdfc3148
  have hBridge3 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge10 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164682224128402975482786797127110938886900662466071257490161712944968046141441 : Int) * (20144740669939496961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00AtanP4 * (q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F00AtanP4 * (q11EdgeS004G011082F00AtanDown ^ 2)) = q11EdgeS004G011082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00AtanDown ^ 2) 4 q11EdgeS004G011082F00AtanP4 q11EdgeS004G011082F00AtanP5 q11EdgeS004G011082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_945a61e64bd7c974 : q11EdgeS004G011082F00AtanP6 = N3.frac (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanP6_exact : (q11EdgeS004G011082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G011082F00AtanP6 = N3.frac (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_945a61e64bd7c974
  have hBridge2 : q11EdgeS004G011082F00AtanP5 = N3.frac (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1c09d756234ca54
  have hBridge3 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4488289281 : Int) * (4488289281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20144740669939496961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F00AtanDown ^ 2) = (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanDown) := pow_two q11EdgeS004G011082F00AtanDown
  have hBridge10 : (q11EdgeS004G011082F00AtanDown ^ 2) = N3.frac (20144740669939496961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3317480698015530947328060570792199796781565624337407388509792238170656974721306878556020595660801 : Int) * (20144740669939496961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F00AtanP5 * (q11EdgeS004G011082F00AtanDown ^ 2)) = N3.frac (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F00AtanP5 * (q11EdgeS004G011082F00AtanDown ^ 2)) = q11EdgeS004G011082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F00AtanDown ^ 2) 5 q11EdgeS004G011082F00AtanP5 q11EdgeS004G011082F00AtanP6 q11EdgeS004G011082F00AtanP5_exact hBridge19
def q11EdgeS004G011082F00AtanSeries : QI := ⟨((10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873 : Rat) / (715 * 2 ^ 520)), ((10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G011082F00AtanShifted : QI := ⟨((58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673 : Rat) / (68187713623046875 * 2 ^ 520)), ((58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G011082F00AtanPositive : QI := ⟨((309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129 : Rat) / (68187713623046875 * 2 ^ 520)), ((309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G011082F00AtanValue : QI := ⟨((1453263673161 : Rat) / 1099511627776), ((1453263673163 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5043d1ab80c07462 : q11EdgeS004G011082F00AtanSeries.lo = N3.frac (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b499f4e9d99d98a : q11EdgeS004G011082F00AtanSeries.hi = N3.frac (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanSeries_exact : atser q11EdgeS004G011082F00AtanRatio = q11EdgeS004G011082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082F00AtanRatio q11EdgeS004G011082F00AtanDown q11EdgeS004G011082F00AtanUp q11EdgeS004G011082F00AtanH0 q11EdgeS004G011082F00AtanP6 q11EdgeS004G011082F00AtanSeries
    q11EdgeS004G011082F00AtanDown_exact q11EdgeS004G011082F00AtanUp_exact q11EdgeS004G011082F00AtanH0_exact q11EdgeS004G011082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F00AtanDown = N3.frac (4488289281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082F00AtanUp = N3.frac (2244144641) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082F00AtanH0 = N3.frac (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4f5bd81f67eabf1
  have hBridge7 : q11EdgeS004G011082F00AtanP6 = N3.frac (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_945a61e64bd7c974
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4488289281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4488289281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (4488289281 : Int) * (142022954439410198088952723639946806254407794207224111517528548094310338005992252333535801946422711942585638971987787974651 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (637440104066356156044733194028928553921842261743137872488872026023186067159781939917655976705867994306857810822508648029526783015931 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanH0) = N3.frac (637440104066356156044733194028928553921842261743137872488872026023186067159781939917655976705867994306857810822508648029526783015931) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4488289281 : Int) * (66829788339052736902229428721149144770482337413663245282221356885140863847619536044401033722561520251692601326325761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) = N3.frac (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) / (13 : Rat)) = N3.frac (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((637440104066356156044733194028928553921842261743137872488872026023186067159781939917655976705867994306857810822508648029526783015931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanH0) - ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) / (13 : Rat))) = N3.frac (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((637440104066356156044733194028928553921842261743137872488872026023186067159781939917655976705867994306857810822508648029526783015931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (299951422653669192731989489931887244475673080213570006743867935976853287382351180994278299722292399208736324639954296210467841 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (10018031403427503707926925971993089765214345207037915848658344823188439180666123001887377981957074961777359399302962431018588153077414599476708549914252899383 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanH0) + ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) / (13 : Rat))) = N3.frac (10018031403427503707926925971993089765214345207037915848658344823188439180666123001887377981957074961777359399302962431018588153077414599476708549914252899383) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2244144641 : Int) * 1099511627776 - (4488289281 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G011082F00AtanUp - q11EdgeS004G011082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((10018031403427503707926925971993089765214345207037915848658344823188439180666123001887377981957074961777359399302962431018588153077414599476708549914252899383 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanH0) + ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F00AtanUp - q11EdgeS004G011082F00AtanDown)) = N3.frac (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082F00AtanSeries.lo = N3.frac (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5043d1ab80c07462
  have hBridge52 : q11EdgeS004G011082F00AtanSeries.hi = N3.frac (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b499f4e9d99d98a
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanH0) - ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) / (13 : Rat))) = q11EdgeS004G011082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanH0) + ((q11EdgeS004G011082F00AtanDown * q11EdgeS004G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F00AtanUp - q11EdgeS004G011082F00AtanDown)) = q11EdgeS004G011082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3c65989c5313057 : q11EdgeS004G011082F00AtanShifted.lo = N3.frac (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62bba392700e8fe7 : q11EdgeS004G011082F00AtanShifted.hi = N3.frac (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanShifted_exact : atanS q11EdgeS004G011082F00AtanReduced = q11EdgeS004G011082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082F00AtanReduced q11EdgeS004G011082F00AtanRatio q11EdgeS004G011082F00AtanIndex q11EdgeS004G011082F00AtanSeries q11EdgeS004G011082F00AtanShifted
    q11EdgeS004G011082F00AtanIndex_exact q11EdgeS004G011082F00AtanRatio_exact q11EdgeS004G011082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082F00AtanSeries.lo = N3.frac (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5043d1ab80c07462
  have hBridge9 : q11EdgeS004G011082F00AtanSeries.hi = N3.frac (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b499f4e9d99d98a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (10018031403427503707926925971960095108722441595837397004765837226296115141842630301145552508999621100165300769393591818049135989164453603766313577331101436873 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G011082F00AtanSeries.lo) = N3.frac (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (10018031405659553921402860417430931784516459115648163520663799196052736406798263795143510400343093825467756158682238686770393888447659902087399673908250375223 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G011082F00AtanSeries.hi) = N3.frac (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082F00AtanShifted.lo = N3.frac (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3c65989c5313057
  have hBridge21 : q11EdgeS004G011082F00AtanShifted.hi = N3.frac (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62bba392700e8fe7
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G011082F00AtanSeries.lo) = q11EdgeS004G011082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G011082F00AtanSeries.hi) = q11EdgeS004G011082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b755f7d2e11e134 : q11EdgeS004G011082F00AtanPositive.lo = N3.frac (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_814b124cb4711ae2 : q11EdgeS004G011082F00AtanPositive.hi = N3.frac (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F00AtanPositive_exact : atanP q11EdgeS004G011082F00AtanMagnitude = q11EdgeS004G011082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082F00AtanMagnitude q11EdgeS004G011082F00AtanReduced q11EdgeS004G011082F00AtanShifted q11EdgeS004G011082F00AtanPositive
    q11EdgeS004G011082F00AtanReduced_exact q11EdgeS004G011082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F00AtanMagnitude = N3.frac (4906322842776378674303) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (1 : Int) * 1247882177350000000000 < (4906322842776378674303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3658440665426378674302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082F00AtanShifted.lo = N3.frac (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3c65989c5313057
  have hBridge24 : q11EdgeS004G011082F00AtanShifted.hi = N3.frac (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62bba392700e8fe7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (58292020058784617525550585516360817144051779789434076815131378817338586434055957391725715042595131927899038989928192675506880256412696507502237399420912299563795632874797191 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F00AtanShifted.hi) = N3.frac (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (58292020058571752628930382043034685073319083581323843253973617414315907617005722132925626039273217559978155283610139727935123439364803449505713702712524320182616735949047673 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F00AtanShifted.lo) = N3.frac (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082F00AtanPositive.lo = N3.frac (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b755f7d2e11e134
  have hBridge46 : q11EdgeS004G011082F00AtanPositive.hi = N3.frac (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814b124cb4711ae2
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F00AtanShifted.hi) = q11EdgeS004G011082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F00AtanShifted.lo) = q11EdgeS004G011082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082F00AtanValue_exact : atanI q11EdgeS004G011082F00AtanArgument = q11EdgeS004G011082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082F00AtanArgument q11EdgeS004G011082F00AtanMagnitude q11EdgeS004G011082F00AtanPositive q11EdgeS004G011082F00AtanValue
    q11EdgeS004G011082F00AtanMagnitude_exact q11EdgeS004G011082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F00AtanArgument = N3.frac (4906322842776378674303) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (0 : Int) * 1247882177350000000000 ≤ (4906322842776378674303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4906322842776378674303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F00AtanPositive.lo = N3.frac (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b755f7d2e11e134
  have hBridge10 : q11EdgeS004G011082F00AtanPositive.hi = N3.frac (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814b124cb4711ae2
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1453263673161 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122700387526410315859992687696997615426908545422758279531322614888872004259457118373916987559392231176135651806130939621610243923994070089759526814906511290046939637538095104 rfl
  have hInt13 : (309348820869159778188306059370391539315145566463453646325944531129845812838717084713172792063752286349667259835434554854814218401678289133880362155795197924935964997794187129 : Int) * 1099511627776 < ((1453263673161 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111347040938163827845950375626175723956581360869320852916732717930001562183477112300236824041909916060152746108989605455548789919036735513553462907733872709953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS004G011082F00AtanPositive.lo) = N3.frac (1453263673161) 1099511627776 := root129_rdn_cert (1453263673161 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1453263673163 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122700389327775399198548259866902666006195206439528010291306591915752803750542924387964244874508720883718370995464899461991709235128971695514507205674096768465351245134036991 rfl
  have hInt17 : (309348820869372643086096499986040542104407977988179746584019742064328887318007596636067248899288871870958912599759118538567417208301784917262681021718739932333708843333138567 : Int) * 1099511627776 ≤ (1453263673163 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111347039136798744507394803456270673377294699852551122156748740903120762692391306286189566726793426352570026919655645615167324607901833907798482516966287231534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS004G011082F00AtanPositive.hi) = N3.frac (1453263673163) 1099511627776 := root129_rup_cert (1453263673163 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082F00AtanValue.lo = N3.frac (1453263673161) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082F00AtanValue.hi = N3.frac (1453263673163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1453263673161 : Int) * 1099511627776 = (1453263673161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082F00AtanPositive.lo) = q11EdgeS004G011082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1453263673163 : Int) * 1099511627776 = (1453263673163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082F00AtanPositive.hi) = q11EdgeS004G011082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082F00 : EV := ⟨⟨((1010729310997 : Rat) / 1099511627776), ((505364655501 : Rat) / 549755813888)⟩, ⟨((2219863995699 : Rat) / 2199023255552), ((2219863995701 : Rat) / 2199023255552)⟩, ⟨((1453263673161 : Rat) / 1099511627776), ((1453263673163 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082F00AtU_exact : edge q11EdgeS004G011082F00U q11EdgeS004G011082Y = q11EdgeS004G011082F00 := by
  refine q11Edge082_exact q11EdgeS004G011082F00U q11EdgeS004G011082Y q11EdgeS004G011082F00LogArgument q11EdgeS004G011082F00AtanArgument q11EdgeS004G011082F00LogValue q11EdgeS004G011082F00AtanValue q11EdgeS004G011082F00
    q11EdgeS004G011082F00LogArgument_exact q11EdgeS004G011082F00AtanArgument_exact q11EdgeS004G011082F00LogValue_exact q11EdgeS004G011082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F00U = N3.frac (14718968528329136022909) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (14718968528329136022909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14718968528329136022909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082F00LogValue.lo = N3.frac (2219863995699) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082F00LogValue.hi = N3.frac (2219863995701) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2219863995699 : Int) * (2199023255552 : Int) = (2219863995699 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) = N3.frac (2219863995699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2219863995701 : Int) * (2199023255552 : Int) = (2219863995701 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) = N3.frac (2219863995701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082F00AtanValue.lo = N3.frac (1453263673161) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082F00AtanValue.hi = N3.frac (1453263673163) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2219863995699 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (20840740147 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) - (1 : Rat)) = N3.frac (20840740147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14718968528329136022909 : Int) * (20840740147 : Int) * (12170496900550460366131466076160000 : Int) = (306754198330778531942463508027623 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) - (1 : Rat))) = N3.frac (306754198330778531942463508027623) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1453263673161 : Int) * (9508200703555047161040207872 : Int) = (8500789859661597361421953125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.lo) = N3.frac (8500789859661597361421953125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((306754198330778531942463508027623 : Int) * 9508200703555047161040207872 + (8500789859661597361421953125 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (11187765218697623154562563508027623 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.lo)) = N3.frac (11187765218697623154562563508027623) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2219863995701 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (20840740149 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) - (1 : Rat)) = N3.frac (20840740149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14718968528329136022909 : Int) * (20840740149 : Int) * (12170496900550460366131466076160000 : Int) = (306754198360216468999121780073441 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) - (1 : Rat))) = N3.frac (306754198360216468999121780073441) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1453263673163 : Int) * (9508200703555047161040207872 : Int) = (8500789859673296256834609375 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.hi) = N3.frac (8500789859673296256834609375) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((306754198360216468999121780073441 : Int) * 9508200703555047161040207872 + (8500789859673296256834609375 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (11187765218742035677747421780073441 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.hi)) = N3.frac (11187765218742035677747421780073441) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1010729310997 : Int) * 12170496900550460366131466076160000 ≤ (11187765218697623154562563508027623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1449429524099182464152680370536448 rfl
  have hInt80 : (11187765218697623154562563508027623 : Int) * 1099511627776 < ((1010729310997 : Int)+1) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10721067376451277901978785705623551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.lo))) = N3.frac (1010729310997) 1099511627776 := root129_rdn_cert (1010729310997 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1010729311002 : Int)-1) * 12170496900550460366131466076160000 < (11187765218742035677747421780073441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1599527582520199452582802899337215 rfl
  have hInt84 : (11187765218742035677747421780073441 : Int) * 1099511627776 ≤ (1010729311002 : Int) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10570969318030260913548663176822784 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.hi))) = N3.frac (1010729311002) 1099511627776 := root129_rup_cert (1010729311002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082F00.g.lo = N3.frac (1010729310997) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1010729310997 : Int) * 1099511627776 = (1010729310997 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.lo))) = q11EdgeS004G011082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082F00.g.hi = N3.frac (505364655501) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1010729311002 : Int) * 549755813888 = (505364655501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F00AtanValue.hi))) = q11EdgeS004G011082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082F00.l.lo = N3.frac (2219863995699) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2219863995699 : Int) * 2199023255552 = (2219863995699 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.lo) = q11EdgeS004G011082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082F00.l.hi = N3.frac (2219863995701) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2219863995701 : Int) * 2199023255552 = (2219863995701 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F00LogValue.hi) = q11EdgeS004G011082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082F00.a.lo = N3.frac (1453263673161) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1453263673161 : Int) * 1099511627776 = (1453263673161 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082F00AtanValue.lo = q11EdgeS004G011082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082F00.a.hi = N3.frac (1453263673163) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1453263673163 : Int) * 1099511627776 = (1453263673163 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082F00AtanValue.hi = q11EdgeS004G011082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082F00_exact : edge (q11EdgeS004G011082X + frequencyEdge 0) q11EdgeS004G011082Y = q11EdgeS004G011082F00 := by
  rw [q11EdgeS004G011082F00U_exact]
  exact q11EdgeS004G011082F00AtU_exact

end Li2Lean.P0.Q11Data
end
