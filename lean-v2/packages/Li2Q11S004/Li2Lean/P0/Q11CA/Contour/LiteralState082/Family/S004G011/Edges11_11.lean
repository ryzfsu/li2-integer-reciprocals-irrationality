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
def q11EdgeS004G011082F02U : Rat := ((25787970977323624432909 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082F02LogArgument : Rat := ((679034336484215561172917984137761671842202281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082F02AtanArgument : Rat := ((25787970977323624432909 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082F02U_exact : q11EdgeS004G011082X + frequencyEdge 2 = q11EdgeS004G011082F02U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 2 + (5 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (25787970977323624432909 : Int) * 5534501224497244205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G011082X + frequencyEdge 2) = N3.frac (25787970977323624432909) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082F02U = N3.frac (25787970977323624432909) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25787970977323624432909 : Int) * 5534501224497244205000 = (25787970977323624432909 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X + frequencyEdge 2) = q11EdgeS004G011082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082F02LogArgument_exact : q11EdgeS004G011082F02U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082F02LogArgument := by
  have hBridge1 : q11EdgeS004G011082F02U = N3.frac (25787970977323624432909) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25787970977323624432909 : Int) * (25787970977323624432909 : Int) * (30630703803961495498646065639406082025000000 : Int) = (665019447127285569495715484137761671842202281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082F02U * q11EdgeS004G011082F02U) = N3.frac (665019447127285569495715484137761671842202281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02U ^ 2) = (q11EdgeS004G011082F02U * q11EdgeS004G011082F02U) := pow_two q11EdgeS004G011082F02U
  have hBridge8 : (q11EdgeS004G011082F02U ^ 2) = N3.frac (665019447127285569495715484137761671842202281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((665019447127285569495715484137761671842202281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (679034336484215561172917984137761671842202281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082F02U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (679034336484215561172917984137761671842202281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082F02LogArgument = N3.frac (679034336484215561172917984137761671842202281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (679034336484215561172917984137761671842202281 : Int) * 30630703803961495498646065639406082025000000 = (679034336484215561172917984137761671842202281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082F02U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082F02AtanArgument_exact : q11EdgeS004G011082F02U / q11EdgeS004G011082Y = q11EdgeS004G011082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G011082F02U = N3.frac (25787970977323624432909) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25787970977323624432909 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (25787970977323624432909 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082F02U / q11EdgeS004G011082Y) = N3.frac (25787970977323624432909) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082F02AtanArgument = N3.frac (25787970977323624432909) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25787970977323624432909 : Int) * 3743646532050000000000 = (25787970977323624432909 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082F02U / q11EdgeS004G011082Y) = q11EdgeS004G011082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082F02LogK : Int := 5
def q11EdgeS004G011082F02LogDown : Rat := ((761701144505 : Rat) / 1099511627776)
def q11EdgeS004G011082F02LogUp : Rat := ((380850572253 : Rat) / 549755813888)
def q11EdgeS004G011082F02LogY : Rat := ((-337810483271 : Rat) / 1861212772281)
theorem q11EdgeS004G011082F02LogK_exact : logRed q11EdgeS004G011082F02LogArgument = q11EdgeS004G011082F02LogK := by
  have hBridge1 : q11EdgeS004G011082F02LogArgument = N3.frac (679034336484215561172917984137761671842202281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11787746101030825974313015710418806812595879 : Int) * 679034336484215561172917984137761671842202281 + (261315717836123141393193904252103809223024473 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082F02LogArgument.num = (679034336484215561172917984137761671842202281 : Int) ∧ q11EdgeS004G011082F02LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (-11787746101030825974313015710418806812595879) (261315717836123141393193904252103809223024473) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 679034336484215561172917984137761671842202281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (679034336484215561172917984137761671842202281 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 679034336484215561172917984137761671842202281 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (490091260863383927978337050230497312400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (679034336484215561172917984137761671842202281 : Int) * 1 * (490091260863383927978337050230497312400000000 : Int) = (679034336484215561172917984137761671842202281 : Int) * 30630703803961495498646065639406082025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082F02LogArgument / pow2z (4 : Int)) = N3.frac (679034336484215561172917984137761671842202281) (490091260863383927978337050230497312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (490091260863383927978337050230497312400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490091260863383927978337050230497312399999999 rfl
  have hInt41 : (4 : Int) * 490091260863383927978337050230497312400000000 < (679034336484215561172917984137761671842202281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76737965999110971605405751491295765926606842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G011082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G011082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 679034336484215561172917984137761671842202281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G011082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G011082F02LogDown_exact : rdn (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK) = q11EdgeS004G011082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogArgument = N3.frac (679034336484215561172917984137761671842202281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980182521726767855956674100460994624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (679034336484215561172917984137761671842202281 : Int) * 1 * (980182521726767855956674100460994624800000000 : Int) = (679034336484215561172917984137761671842202281 : Int) * 30630703803961495498646065639406082025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK) = N3.frac (679034336484215561172917984137761671842202281) (980182521726767855956674100460994624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (980182521726767855956674100460994624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (761701144505 : Int) * 980182521726767855956674100460994624800000000 ≤ (679034336484215561172917984137761671842202281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479851819060712532623929815549917870970157056 rfl
  have hInt18 : (679034336484215561172917984137761671842202281 : Int) * 1099511627776 < ((761701144505 : Int)+1) * 980182521726767855956674100460994624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500330702666055323332744284911076753829842943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK)) = N3.frac (761701144505) 1099511627776 := root129_rdn_cert (761701144505 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F02LogDown = N3.frac (761701144505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (761701144505 : Int) * 1099511627776 = (761701144505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK)) = q11EdgeS004G011082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F02LogUp_exact : rup (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK) = q11EdgeS004G011082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogArgument = N3.frac (679034336484215561172917984137761671842202281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (980182521726767855956674100460994624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (679034336484215561172917984137761671842202281 : Int) * 1 * (980182521726767855956674100460994624800000000 : Int) = (679034336484215561172917984137761671842202281 : Int) * 30630703803961495498646065639406082025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK) = N3.frac (679034336484215561172917984137761671842202281) (980182521726767855956674100460994624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (980182521726767855956674100460994624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((761701144506 : Int)-1) * 980182521726767855956674100460994624800000000 < (679034336484215561172917984137761671842202281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479851819060712532623929815549917870970157055 rfl
  have hInt18 : (679034336484215561172917984137761671842202281 : Int) * 1099511627776 ≤ (761701144506 : Int) * 980182521726767855956674100460994624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500330702666055323332744284911076753829842944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK)) = N3.frac (761701144506) 1099511627776 := root129_rup_cert (761701144506 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F02LogUp = N3.frac (380850572253) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (761701144506 : Int) * 549755813888 = (380850572253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082F02LogArgument / pow2z q11EdgeS004G011082F02LogK)) = q11EdgeS004G011082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F02LogY_exact : logCoordinate q11EdgeS004G011082F02LogDown = q11EdgeS004G011082F02LogY := by
  have hBridge1 : q11EdgeS004G011082F02LogDown = N3.frac (761701144505) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((761701144505 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-337810483271 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082F02LogDown - (1 : Rat)) = N3.frac (-337810483271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((761701144505 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1861212772281 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082F02LogDown + (1 : Rat)) = N3.frac (1861212772281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-337810483271 : Int) * 1099511627776 * (1861212772281 : Int) = (-337810483271 : Int) * 1099511627776 * (1861212772281 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082F02LogDown - (1 : Rat)) / (q11EdgeS004G011082F02LogDown + (1 : Rat))) = N3.frac (-337810483271) (1861212772281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082F02LogDown = ((q11EdgeS004G011082F02LogDown - (1 : Rat)) / (q11EdgeS004G011082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082F02LogDown = N3.frac (-337810483271) (1861212772281) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt23 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-337810483271 : Int) * 1861212772281 = (-337810483271 : Int) * 1861212772281 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082F02LogDown = q11EdgeS004G011082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082F02LogH0 : Rat := ((64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444 : Rat) / 64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795)
def q11EdgeS004G011082F02LogH1 : Rat := ((6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489 : Rat) / 18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595)
def q11EdgeS004G011082F02LogH2 : Rat := ((1092720059803254353197270623275053702455818114406312653109489537878069202464 : Rat) / 5334769010250982516198219005157775340840799518563176545092705465991649042395)
def q11EdgeS004G011082F02LogH3 : Rat := ((45158041339447083458642552001217608055480135196317 : Rat) / 308002021605541267977923291511279534546696381153039)
def q11EdgeS004G011082F02LogH4 : Rat := ((1449343930525602234041020 : Rat) / 12701747606907060393790857)
def q11EdgeS004G011082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F02LogP1 : Rat := ((114115922607786570859441 : Rat) / 3464112983701925561942961)
def q11EdgeS004G011082F02LogP2 : Rat := ((13022443792626334195091399956282295753378832481 : Rat) / 12000078763852257193945063305634267579741417447521)
def q11EdgeS004G011082F02LogP3 : Rat := ((1486068188003597385083156047968795975064024441351761530811237336303121 : Rat) / 41569628651306357269077031209021626032525710534258518533189912722012849681)
def q11EdgeS004G011082F02LogP4 : Rat := ((169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361 : Rat) / 144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441)
def q11EdgeS004G011082F02LogP5 : Rat := ((19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201 : Rat) / 498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801)
def q11EdgeS004G011082F02LogP6 : Rat := ((2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641 : Rat) / 1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761)
theorem q11EdgeS004G011082F02LogH6_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 6 0 = q11EdgeS004G011082F02LogH6 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082F02LogH5_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 5 1 = q11EdgeS004G011082F02LogH5 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114115922607786570859441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3464112983701925561942961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH6)) = q11EdgeS004G011082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 5 0 q11EdgeS004G011082F02LogH6 q11EdgeS004G011082F02LogH5 q11EdgeS004G011082F02LogH6_exact hBridge32
theorem q11EdgeS004G011082F02LogH4_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 4 2 = q11EdgeS004G011082F02LogH4 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH4 = N3.frac (1449343930525602234041020) (12701747606907060393790857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38105242820721181181372571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114115922607786570859441 : Int) * (1 : Int) * (38105242820721181181372571 : Int) = (114115922607786570859441 : Int) * 3464112983701925561942961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH5) = N3.frac (114115922607786570859441) (38105242820721181181372571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38105242820721181181372571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12701747606907060393790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38105242820721181181372571 + (114115922607786570859441 : Int) * 9) * (12701747606907060393790857 : Int) = (1449343930525602234041020 : Int) * 9 * 38105242820721181181372571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH5)) = N3.frac (1449343930525602234041020) (12701747606907060393790857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12701747606907060393790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12701747606907060393790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1449343930525602234041020 : Int) * 12701747606907060393790857 = (1449343930525602234041020 : Int) * 12701747606907060393790857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH5)) = q11EdgeS004G011082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 4 1 q11EdgeS004G011082F02LogH5 q11EdgeS004G011082F02LogH4 q11EdgeS004G011082F02LogH5_exact hBridge32
theorem q11EdgeS004G011082F02LogH3_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 3 3 = q11EdgeS004G011082F02LogH3 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH3 = N3.frac (45158041339447083458642552001217608055480135196317) (308002021605541267977923291511279534546696381153039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F02LogH4 = N3.frac (1449343930525602234041020) (12701747606907060393790857) := rfl
  have hInt19 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12701747606907060393790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44000288800791609711131898787325647792385197307577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114115922607786570859441 : Int) * (1449343930525602234041020 : Int) * (44000288800791609711131898787325647792385197307577 : Int) = (165393219807924821072950459127422894727848269820 : Int) * 3464112983701925561942961 * 12701747606907060393790857 := rfl
  have hBridge23 : ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH4) = N3.frac (165393219807924821072950459127422894727848269820) (44000288800791609711131898787325647792385197307577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44000288800791609711131898787325647792385197307577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308002021605541267977923291511279534546696381153039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44000288800791609711131898787325647792385197307577 + (165393219807924821072950459127422894727848269820 : Int) * 7) * (308002021605541267977923291511279534546696381153039 : Int) = (45158041339447083458642552001217608055480135196317 : Int) * 7 * 44000288800791609711131898787325647792385197307577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH4)) = N3.frac (45158041339447083458642552001217608055480135196317) (308002021605541267977923291511279534546696381153039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308002021605541267977923291511279534546696381153039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308002021605541267977923291511279534546696381153039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45158041339447083458642552001217608055480135196317 : Int) * 308002021605541267977923291511279534546696381153039 = (45158041339447083458642552001217608055480135196317 : Int) * 308002021605541267977923291511279534546696381153039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH4)) = q11EdgeS004G011082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 3 2 q11EdgeS004G011082F02LogH4 q11EdgeS004G011082F02LogH3 q11EdgeS004G011082F02LogH4_exact hBridge32
theorem q11EdgeS004G011082F02LogH2_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 2 4 = q11EdgeS004G011082F02LogH2 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH2 = N3.frac (1092720059803254353197270623275053702455818114406312653109489537878069202464) (5334769010250982516198219005157775340840799518563176545092705465991649042395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F02LogH3 = N3.frac (45158041339447083458642552001217608055480135196317) (308002021605541267977923291511279534546696381153039) := rfl
  have hInt19 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308002021605541267977923291511279534546696381153039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1066953802050196503239643801031555068168159903712635309018541093198329808479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114115922607786570859441 : Int) * (45158041339447083458642552001217608055480135196317 : Int) * (1066953802050196503239643801031555068168159903712635309018541093198329808479 : Int) = (5153251550611569991525364448699726857531642138735468818189688935947878797 : Int) * 3464112983701925561942961 * 308002021605541267977923291511279534546696381153039 := rfl
  have hBridge23 : ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH3) = N3.frac (5153251550611569991525364448699726857531642138735468818189688935947878797) (1066953802050196503239643801031555068168159903712635309018541093198329808479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1066953802050196503239643801031555068168159903712635309018541093198329808479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5334769010250982516198219005157775340840799518563176545092705465991649042395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1066953802050196503239643801031555068168159903712635309018541093198329808479 + (5153251550611569991525364448699726857531642138735468818189688935947878797 : Int) * 5) * (5334769010250982516198219005157775340840799518563176545092705465991649042395 : Int) = (1092720059803254353197270623275053702455818114406312653109489537878069202464 : Int) * 5 * 1066953802050196503239643801031555068168159903712635309018541093198329808479 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH3)) = N3.frac (1092720059803254353197270623275053702455818114406312653109489537878069202464) (5334769010250982516198219005157775340840799518563176545092705465991649042395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5334769010250982516198219005157775340840799518563176545092705465991649042395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5334769010250982516198219005157775340840799518563176545092705465991649042395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1092720059803254353197270623275053702455818114406312653109489537878069202464 : Int) * 5334769010250982516198219005157775340840799518563176545092705465991649042395 = (1092720059803254353197270623275053702455818114406312653109489537878069202464 : Int) * 5334769010250982516198219005157775340840799518563176545092705465991649042395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH3)) = q11EdgeS004G011082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 2 3 q11EdgeS004G011082F02LogH3 q11EdgeS004G011082F02LogH2 q11EdgeS004G011082F02LogH3_exact hBridge32
theorem q11EdgeS004G011082F02LogH1_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 1 5 = q11EdgeS004G011082F02LogH1 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH1 = N3.frac (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489) (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F02LogH2 = N3.frac (1092720059803254353197270623275053702455818114406312653109489537878069202464) (5334769010250982516198219005157775340840799518563176545092705465991649042395) := rfl
  have hInt19 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5334769010250982516198219005157775340840799518563176545092705465991649042395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114115922607786570859441 : Int) * (1092720059803254353197270623275053702455818114406312653109489537878069202464 : Int) * (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) = (124696757776484087172763444143253782903581866509335548421066695408802024197853588519695781914862624 : Int) * 3464112983701925561942961 * 5334769010250982516198219005157775340840799518563176545092705465991649042395 := rfl
  have hBridge23 : ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH2) = N3.frac (124696757776484087172763444143253782903581866509335548421066695408802024197853588519695781914862624) (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 + (124696757776484087172763444143253782903581866509335548421066695408802024197853588519695781914862624 : Int) * 3) * (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) = (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489 : Int) * 3 * 18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH2)) = N3.frac (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489) (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489 : Int) * 18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 = (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489 : Int) * 18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH2)) = q11EdgeS004G011082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 1 4 q11EdgeS004G011082F02LogH2 q11EdgeS004G011082F02LogH1 q11EdgeS004G011082F02LogH2_exact hBridge32
theorem q11EdgeS004G011082F02LogH0_exact : hsum (q11EdgeS004G011082F02LogY ^ 2) 0 6 = q11EdgeS004G011082F02LogH0 := by
  have hBridge1 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt2 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge6 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge8 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F02LogH0 = N3.frac (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444) (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F02LogH1 = N3.frac (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489) (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595) := rfl
  have hInt19 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114115922607786570859441 : Int) * (6284777622263517206580954454611019352389210496279027142590164931581077696431571664719753959001806489 : Int) * (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) = (717193196749372432641544408807542851593131872452567387417865267363762225036706739409188772952697000241856510031524300712649 : Int) * 3464112983701925561942961 * 18480242593461099358224573031403296708456885889309074782507294708516827016701154228600174531260831595 := rfl
  have hBridge23 : ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH1) = N3.frac (717193196749372432641544408807542851593131872452567387417865267363762225036706739409188772952697000241856510031524300712649) (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 + (717193196749372432641544408807542851593131872452567387417865267363762225036706739409188772952697000241856510031524300712649 : Int) * 1) * (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) = (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444 : Int) * 1 * 64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH1)) = N3.frac (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444) (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444 : Int) * 64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 = (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444 : Int) * 64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F02LogY ^ 2) * q11EdgeS004G011082F02LogH1)) = q11EdgeS004G011082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 0 5 q11EdgeS004G011082F02LogH1 q11EdgeS004G011082F02LogH0 q11EdgeS004G011082F02LogH1_exact hBridge32
theorem q11EdgeS004G011082F02LogP0_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F02LogP0 := by
  have hBridge1 : q11EdgeS004G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082F02LogP1_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F02LogP1 := by
  have hBridge1 : q11EdgeS004G011082F02LogP1 = N3.frac (114115922607786570859441) (3464112983701925561942961) := rfl
  have hBridge2 : q11EdgeS004G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt4 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge8 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge10 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (114115922607786570859441 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1 * 3464112983701925561942961 := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogP0 * (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114115922607786570859441 : Int) * 3464112983701925561942961 = (114115922607786570859441 : Int) * 3464112983701925561942961 := rfl
  have hBridge19 : (q11EdgeS004G011082F02LogP0 * (q11EdgeS004G011082F02LogY ^ 2)) = q11EdgeS004G011082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 0 q11EdgeS004G011082F02LogP0 q11EdgeS004G011082F02LogP1 q11EdgeS004G011082F02LogP0_exact hBridge19
theorem q11EdgeS004G011082F02LogP2_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F02LogP2 := by
  have hBridge1 : q11EdgeS004G011082F02LogP2 = N3.frac (13022443792626334195091399956282295753378832481) (12000078763852257193945063305634267579741417447521) := rfl
  have hBridge2 : q11EdgeS004G011082F02LogP1 = N3.frac (114115922607786570859441) (3464112983701925561942961) := rfl
  have hBridge3 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt4 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge8 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge10 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge9.trans hBridge8
  have hInt11 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12000078763852257193945063305634267579741417447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114115922607786570859441 : Int) * (114115922607786570859441 : Int) * (12000078763852257193945063305634267579741417447521 : Int) = (13022443792626334195091399956282295753378832481 : Int) * 3464112983701925561942961 * 3464112983701925561942961 := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogP1 * (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (13022443792626334195091399956282295753378832481) (12000078763852257193945063305634267579741417447521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12000078763852257193945063305634267579741417447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12000078763852257193945063305634267579741417447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13022443792626334195091399956282295753378832481 : Int) * 12000078763852257193945063305634267579741417447521 = (13022443792626334195091399956282295753378832481 : Int) * 12000078763852257193945063305634267579741417447521 := rfl
  have hBridge19 : (q11EdgeS004G011082F02LogP1 * (q11EdgeS004G011082F02LogY ^ 2)) = q11EdgeS004G011082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 1 q11EdgeS004G011082F02LogP1 q11EdgeS004G011082F02LogP2 q11EdgeS004G011082F02LogP1_exact hBridge19
theorem q11EdgeS004G011082F02LogP3_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F02LogP3 := by
  have hBridge1 : q11EdgeS004G011082F02LogP3 = N3.frac (1486068188003597385083156047968795975064024441351761530811237336303121) (41569628651306357269077031209021626032525710534258518533189912722012849681) := rfl
  have hBridge2 : q11EdgeS004G011082F02LogP2 = N3.frac (13022443792626334195091399956282295753378832481) (12000078763852257193945063305634267579741417447521) := rfl
  have hBridge3 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt4 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge8 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge10 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge9.trans hBridge8
  have hInt11 : (12000078763852257193945063305634267579741417447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41569628651306357269077031209021626032525710534258518533189912722012849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13022443792626334195091399956282295753378832481 : Int) * (114115922607786570859441 : Int) * (41569628651306357269077031209021626032525710534258518533189912722012849681 : Int) = (1486068188003597385083156047968795975064024441351761530811237336303121 : Int) * 12000078763852257193945063305634267579741417447521 * 3464112983701925561942961 := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogP2 * (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (1486068188003597385083156047968795975064024441351761530811237336303121) (41569628651306357269077031209021626032525710534258518533189912722012849681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41569628651306357269077031209021626032525710534258518533189912722012849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41569628651306357269077031209021626032525710534258518533189912722012849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1486068188003597385083156047968795975064024441351761530811237336303121 : Int) * 41569628651306357269077031209021626032525710534258518533189912722012849681 = (1486068188003597385083156047968795975064024441351761530811237336303121 : Int) * 41569628651306357269077031209021626032525710534258518533189912722012849681 := rfl
  have hBridge19 : (q11EdgeS004G011082F02LogP2 * (q11EdgeS004G011082F02LogY ^ 2)) = q11EdgeS004G011082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 2 q11EdgeS004G011082F02LogP2 q11EdgeS004G011082F02LogP3 q11EdgeS004G011082F02LogP2_exact hBridge19
theorem q11EdgeS004G011082F02LogP4_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F02LogP4 := by
  have hBridge1 : q11EdgeS004G011082F02LogP4 = N3.frac (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361) (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441) := rfl
  have hBridge2 : q11EdgeS004G011082F02LogP3 = N3.frac (1486068188003597385083156047968795975064024441351761530811237336303121) (41569628651306357269077031209021626032525710534258518533189912722012849681) := rfl
  have hBridge3 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt4 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge8 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge10 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge9.trans hBridge8
  have hInt11 : (41569628651306357269077031209021626032525710534258518533189912722012849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1486068188003597385083156047968795975064024441351761530811237336303121 : Int) * (114115922607786570859441 : Int) * (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 : Int) = (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361 : Int) * 41569628651306357269077031209021626032525710534258518533189912722012849681 * 3464112983701925561942961 := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogP3 * (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361) (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361 : Int) * 144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 = (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361 : Int) * 144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 := rfl
  have hBridge19 : (q11EdgeS004G011082F02LogP3 * (q11EdgeS004G011082F02LogY ^ 2)) = q11EdgeS004G011082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 3 q11EdgeS004G011082F02LogP3 q11EdgeS004G011082F02LogP4 q11EdgeS004G011082F02LogP3_exact hBridge19
theorem q11EdgeS004G011082F02LogP5_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F02LogP5 := by
  have hBridge1 : q11EdgeS004G011082F02LogP5 = N3.frac (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201) (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801) := rfl
  have hBridge2 : q11EdgeS004G011082F02LogP4 = N3.frac (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361) (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441) := rfl
  have hBridge3 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt4 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge8 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge10 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge9.trans hBridge8
  have hInt11 : (144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169584042332112142965562930990495699327282847891710120623009290762565264282113020434660615361 : Int) * (114115922607786570859441 : Int) * (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 : Int) = (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201 : Int) * 144001890338657917077074595049895818507456253682927855448108789936494755974294708274806554789045441 * 3464112983701925561942961 := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogP4 * (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201) (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201 : Int) * 498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 = (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201 : Int) * 498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 := rfl
  have hBridge19 : (q11EdgeS004G011082F02LogP4 * (q11EdgeS004G011082F02LogY ^ 2)) = q11EdgeS004G011082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 4 q11EdgeS004G011082F02LogP4 q11EdgeS004G011082F02LogP5 q11EdgeS004G011082F02LogP4_exact hBridge19
theorem q11EdgeS004G011082F02LogP6_exact : (q11EdgeS004G011082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F02LogP6 := by
  have hBridge1 : q11EdgeS004G011082F02LogP6 = N3.frac (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641) (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761) := rfl
  have hBridge2 : q11EdgeS004G011082F02LogP5 = N3.frac (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201) (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801) := rfl
  have hBridge3 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hInt4 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge8 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge10 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge9.trans hBridge8
  have hInt11 : (498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19352239450286910963427747273344704174094116609231420437099443352580535907798949676544975221213658761736655696473201 : Int) * (114115922607786570859441 : Int) * (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 : Int) = (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641 : Int) * 498838817999765765139242621318859911203252173307817173975097849502479231948380461831076864531634983891358324538850479090801 * 3464112983701925561942961 := rfl
  have hBridge15 : (q11EdgeS004G011082F02LogP5 * (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641) (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641 : Int) * 1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 = (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641 : Int) * 1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 := rfl
  have hBridge19 : (q11EdgeS004G011082F02LogP5 * (q11EdgeS004G011082F02LogY ^ 2)) = q11EdgeS004G011082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02LogY ^ 2) 5 q11EdgeS004G011082F02LogP5 q11EdgeS004G011082F02LogP6 q11EdgeS004G011082F02LogP5_exact hBridge19
def q11EdgeS004G011082F02LogPositive : QI := ⟨((1703511186381 : Rat) / 549755813888), ((851755593455 : Rat) / 274877906944)⟩
theorem q11EdgeS004G011082F02LogPositive_exact : logPos q11EdgeS004G011082F02LogArgument q11EdgeS004G011082F02LogK = q11EdgeS004G011082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082F02LogArgument q11EdgeS004G011082F02LogK q11EdgeS004G011082F02LogDown q11EdgeS004G011082F02LogUp q11EdgeS004G011082F02LogY q11EdgeS004G011082F02LogH0 q11EdgeS004G011082F02LogP6 q11EdgeS004G011082F02LogPositive
    q11EdgeS004G011082F02LogDown_exact q11EdgeS004G011082F02LogUp_exact q11EdgeS004G011082F02LogY_exact q11EdgeS004G011082F02LogH0_exact q11EdgeS004G011082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F02LogDown = N3.frac (761701144505) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082F02LogUp = N3.frac (380850572253) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082F02LogY = N3.frac (-337810483271) (1861212772281) := rfl
  have hBridge7 : q11EdgeS004G011082F02LogH0 = N3.frac (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444) (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795) := rfl
  have hBridge8 : q11EdgeS004G011082F02LogP6 = N3.frac (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641) (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (761701144505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761701144504 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1861212772281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1861212772280 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-337810483271 : Int) * 1 < (0 : Int) * 1861212772281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337810483270 rfl
  have hBridge16 : q11EdgeS004G011082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082F02LogY) = N3.frac (337810483271) (1861212772281) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-337810483271) (1861212772281))
  have hInt18 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-337810483271 : Int) * (64734841506719312292177680811394564789343827446955771380888755953515263658412199341064053054512519932966174825850669117365444 : Int) * (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) = (-21868108093856440679169313107897181334950958660836963247940621662146969627723208523926835517710858065875324042416888798215935655955487324 : Int) * 1861212772281 * 64017648309969939859536136402587021937750695574503203993470890686151501433375492601654864281559822932724318315819144816652795 := rfl
  have hBridge22 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0) = N3.frac (-21868108093856440679169313107897181334950958660836963247940621662146969627723208523926835517710858065875324042416888798215935655955487324) (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21868108093856440679169313107897181334950958660836963247940621662146969627723208523926835517710858065875324042416888798215935655955487324 : Int) * (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) = (-43736216187712881358338626215794362669901917321673926495881243324293939255446417047853671035421716131750648084833777596431871311910974648 : Int) * 1 * 119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) = N3.frac (-43736216187712881358338626215794362669901917321673926495881243324293939255446417047853671035421716131750648084833777596431871311910974648) (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3216239000513578632017311361093891613875154204194511714761516749620723639280613676454772506899008948210900220417567457817331175028788904801928219130588097786841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337810483271 : Int) * (2208398659396295263064140816231895944056335353625949145741663020313531570427991395518659856480467677984887731041048789282443041143194340641 : Int) * (3216239000513578632017311361093891613875154204194511714761516749620723639280613676454772506899008948210900220417567457817331175028788904801928219130588097786841 : Int) = (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * 1861212772281 * 1728034026207510395621227200521449446903229669871781955259194847279336146310906692693492717044463465954233193110942143563345605865791248478301801761 := rfl
  have hBridge32 : ((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) = N3.frac (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711) (3216239000513578632017311361093891613875154204194511714761516749620723639280613676454772506899008948210900220417567457817331175028788904801928219130588097786841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1861212772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-337810483271 : Int) * (-337810483271 : Int) * (3464112983701925561942961 : Int) = (114115922607786570859441 : Int) * 1861212772281 * 1861212772281 := rfl
  have hBridge37 : (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) = N3.frac (114115922607786570859441) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082F02LogY ^ 2) = (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogY) := pow_two q11EdgeS004G011082F02LogY
  have hBridge39 : (q11EdgeS004G011082F02LogY ^ 2) = N3.frac (114115922607786570859441) (3464112983701925561942961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3464112983701925561942961 - (114115922607786570859441 : Int) * 1) * (3464112983701925561942961 : Int) = (3349997061094138991083520 : Int) * 1 * 3464112983701925561942961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2)) = N3.frac (3349997061094138991083520) (3464112983701925561942961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3216239000513578632017311361093891613875154204194511714761516749620723639280613676454772506899008948210900220417567457817331175028788904801928219130588097786841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3464112983701925561942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3110288622278936885773124875801416238920385940118817818506834757138394677164421619439400442791816977960340899257644783044460788648202951931272596719509040005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3349997061094138991083520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * 3464112983701925561942961 * (3110288622278936885773124875801416238920385940118817818506834757138394677164421619439400442791816977960340899257644783044460788648202951931272596719509040005120 : Int) = (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * 3216239000513578632017311361093891613875154204194511714761516749620723639280613676454772506899008948210900220417567457817331175028788904801928219130588097786841 * (3349997061094138991083520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))) = N3.frac (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711) (3110288622278936885773124875801416238920385940118817818506834757138394677164421619439400442791816977960340899257644783044460788648202951931272596719509040005120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3110288622278936885773124875801416238920385940118817818506834757138394677164421619439400442791816977960340899257644783044460788648202951931272596719509040005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * (1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 : Int) = (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * 1 * 3110288622278936885773124875801416238920385940118817818506834757138394677164421619439400442791816977960340899257644783044460788648202951931272596719509040005120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2)))) = N3.frac (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711) (1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G011082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G011082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((380850572253 : Int) * 1099511627776 - (761701144505 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G011082F02LogUp - q11EdgeS004G011082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (761701144505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (761701144505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (761701144505 : Int) = (1 : Int) * 1099511627776 * (761701144505 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082F02LogUp - q11EdgeS004G011082F02LogDown) / q11EdgeS004G011082F02LogDown) = N3.frac (1) (761701144505) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (488759640643832939192919623340222551830346362018671371479645461836033449268694825911905783867285525108053569883344180192700981073289035303485693770208563429376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43736216187712881358338626215794362669901917321673926495881243324293939255446417047853671035421716131750648084833777596431871311910974648 : Int) * 1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 - (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * 119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395) * (488759640643832939192919623340222551830346362018671371479645461836033449268694825911905783867285525108053569883344180192700981073289035303485693770208563429376 : Int) = (-179407586796360713690194435335458239433024801791413039674457770130987105852342937215984016080970089038924111683149328494692371746750559783061740934460729333743 : Int) * 119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 * 1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) = N3.frac (-179407586796360713690194435335458239433024801791413039674457770130987105852342937215984016080970089038924111683149328494692371746750559783061740934460729333743) (488759640643832939192919623340222551830346362018671371479645461836033449268694825911905783867285525108053569883344180192700981073289035303485693770208563429376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (488759640643832939192919623340222551830346362018671371479645461836033449268694825911905783867285525108053569883344180192700981073289035303485693770208563429376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46611751617797178191463434537908797438654552652232300899471803840258927275533182707968309771278908263020855892500322360296342952088264017437524201413017600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-179407586796360713690194435335458239433024801791413039674457770130987105852342937215984016080970089038924111683149328494692371746750559783061740934460729333743 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 488759640643832939192919623340222551830346362018671371479645461836033449268694825911905783867285525108053569883344180192700981073289035303485693770208563429376) * (46611751617797178191463434537908797438654552652232300899471803840258927275533182707968309771278908263020855892500322360296342952088264017437524201413017600000000000000000000 : Int) = (144434380304571491081951899550953731171539054271937930070773297824695879850882486385799749357268081430149471825340967329971626681109289989929911731317148772700713589556224321 : Int) * 488759640643832939192919623340222551830346362018671371479645461836033449268694825911905783867285525108053569883344180192700981073289035303485693770208563429376 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogK : Rat) * L2.lo)) = N3.frac (144434380304571491081951899550953731171539054271937930070773297824695879850882486385799749357268081430149471825340967329971626681109289989929911731317148772700713589556224321) (46611751617797178191463434537908797438654552652232300899471803840258927275533182707968309771278908263020855892500322360296342952088264017437524201413017600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43736216187712881358338626215794362669901917321673926495881243324293939255446417047853671035421716131750648084833777596431871311910974648 : Int) * 1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 + (746020218385691027922705485401693170066255425857624563089060796611343589746995345625988189815934287472170131857655359446191529044113416524608405916711 : Int) * 119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395) * (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 : Int) = (-6279265521460180174671602622441517701318618321241837019738281566625211179382443828125542959062212940411789584522483596445815103320055953436665769164740596513363 : Int) * 119150464685909226177742096168558753401112736719657186284004826677446338277583345804770055157830763387563308248491655421616960036977175395 * 1555144311139468442886562437900708119460192970059408909253417378569197338582210809719700221395908488980170449628822391522230394324101475965636298359754520002560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) = N3.frac (-6279265521460180174671602622441517701318618321241837019738281566625211179382443828125542959062212940411789584522483596445815103320055953436665769164740596513363) (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (761701144505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6279265521460180174671602622441517701318618321241837019738281566625211179382443828125542959062212940411789584522483596445815103320055953436665769164740596513363 : Int) * 761701144505 + (1 : Int) * 17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160) * (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 : Int) = (-6279265521437721776721247618239472141971427972472016875498227326716441658077467867021575576088959622002880817566131292958977839168734531840969966547178006952531 : Int) * 17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 * 761701144505 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogUp - q11EdgeS004G011082F02LogDown) / q11EdgeS004G011082F02LogDown)) = N3.frac (-6279265521437721776721247618239472141971427972472016875498227326716441658077467867021575576088959622002880817566131292958977839168734531840969966547178006952531) (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (326282261324580247340244041765361582070581868565626106296302626881812490928732278955778168398952357841145991247502256522074400664617848122062669409891123200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6279265521437721776721247618239472141971427972472016875498227326716441658077467867021575576088959622002880817566131292958977839168734531840969966547178006952531 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160) * (326282261324580247340244041765361582070581868565626106296302626881812490928732278955778168398952357841145991247502256522074400664617848122062669409891123200000000000000000000 : Int) = (1011040662445471339111007095601149327630384605495453527380752921679711951359655510080831453973452999166282482196348681009225454202021016946185591337183700712695736025212557113 : Int) * 17106587422534152871752186816907789314062122670653498001787591164261170724404318906916702435354993378781874945917046306744534337565116235621999281957299720028160 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogUp - q11EdgeS004G011082F02LogDown) / q11EdgeS004G011082F02LogDown)) + ((q11EdgeS004G011082F02LogK : Rat) * L2.hi)) = N3.frac (1011040662445471339111007095601149327630384605495453527380752921679711951359655510080831453973452999166282482196348681009225454202021016946185591337183700712695736025212557113) (326282261324580247340244041765361582070581868565626106296302626881812490928732278955778168398952357841145991247502256522074400664617848122062669409891123200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46611751617797178191463434537908797438654552652232300899471803840258927275533182707968309771278908263020855892500322360296342952088264017437524201413017600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3407022372762 : Int) * 46611751617797178191463434537908797438654552652232300899471803840258927275533182707968309771278908263020855892500322360296342952088264017437524201413017600000000000000000000 ≤ (144434380304571491081951899550953731171539054271937930070773297824695879850882486385799749357268081430149471825340967329971626681109289989929911731317148772700713589556224321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36900624132529818096488326680754931631926023614835621951812720264458457772982266137342440109919384908779466368809137946014950639959648059538186868855619329728156655310340096 rfl
  have hInt115 : (144434380304571491081951899550953731171539054271937930070773297824695879850882486385799749357268081430149471825340967329971626681109289989929911731317148772700713589556224321 : Int) * 1099511627776 < ((3407022372762 : Int)+1) * 46611751617797178191463434537908797438654552652232300899471803840258927275533182707968309771278908263020855892500322360296342952088264017437524201413017600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9711127485267360094975107857153865806728529037396678947659083575800469502550916570625869661359523354241389523691184414281392312128615957899337332557398270271843344689659903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogK : Rat) * L2.lo))) = N3.frac (3407022372762) 1099511627776 := root129_rdn_cert (3407022372762 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (326282261324580247340244041765361582070581868565626106296302626881812490928732278955778168398952357841145991247502256522074400664617848122062669409891123200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3407022373820 : Int)-1) * 326282261324580247340244041765361582070581868565626106296302626881812490928732278955778168398952357841145991247502256522074400664617848122062669409891123200000000000000000000 < (1011040662445471339111007095601149327630384605495453527380752921679711951359655510080831453973452999166282482196348681009225454202021016946185591337183700712695736025212557113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42855358581488296912549724352883418197589598145632626849692953001313303337535468877537360120069682940142729727058096139055300157832925772884762951516525295862847709997170687 rfl
  have hInt119 : (1011040662445471339111007095601149327630384605495453527380752921679711951359655510080831453973452999166282482196348681009225454202021016946185591337183700712695736025212557113 : Int) * 1099511627776 ≤ (3407022373820 : Int) * 326282261324580247340244041765361582070581868565626106296302626881812490928732278955778168398952357841145991247502256522074400664617848122062669409891123200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283426902743091950427694317412478163872992270419993479446609673880499187591196810078240808278882674901003261520444160383019100506784922349177906458374597904137152290002829312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogUp - q11EdgeS004G011082F02LogDown) / q11EdgeS004G011082F02LogDown)) + ((q11EdgeS004G011082F02LogK : Rat) * L2.hi))) = N3.frac (3407022373820) 1099511627776 := root129_rup_cert (3407022373820 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082F02LogPositive.lo = N3.frac (1703511186381) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G011082F02LogPositive.hi = N3.frac (851755593455) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3407022372762 : Int) * 549755813888 = (1703511186381 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogK : Rat) * L2.lo))) = q11EdgeS004G011082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3407022373820 : Int) * 274877906944 = (851755593455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082F02LogY * q11EdgeS004G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F02LogY) * q11EdgeS004G011082F02LogP6) / ((1 : Rat) - (q11EdgeS004G011082F02LogY ^ 2))))) + ((q11EdgeS004G011082F02LogUp - q11EdgeS004G011082F02LogDown) / q11EdgeS004G011082F02LogDown)) + ((q11EdgeS004G011082F02LogK : Rat) * L2.hi))) = q11EdgeS004G011082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082F02LogValue : QI := ⟨((1703511186381 : Rat) / 549755813888), ((851755593455 : Rat) / 274877906944)⟩
theorem q11EdgeS004G011082F02LogValue_exact : logI q11EdgeS004G011082F02LogArgument = q11EdgeS004G011082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082F02LogArgument q11EdgeS004G011082F02LogK q11EdgeS004G011082F02LogPositive q11EdgeS004G011082F02LogValue q11EdgeS004G011082F02LogK_exact q11EdgeS004G011082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F02LogArgument = N3.frac (679034336484215561172917984137761671842202281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (679034336484215561172917984137761671842202281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679034336484215561172917984137761671842202280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F02LogPositive.lo = N3.frac (1703511186381) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G011082F02LogPositive.hi = N3.frac (851755593455) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G011082F02LogValue.lo = N3.frac (1703511186381) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G011082F02LogValue.hi = N3.frac (851755593455) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1703511186381 : Int) * 549755813888 = (1703511186381 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G011082F02LogPositive.lo = q11EdgeS004G011082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (851755593455 : Int) * 274877906944 = (851755593455 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G011082F02LogPositive.hi = q11EdgeS004G011082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082F02AtanMagnitude : Rat := ((25787970977323624432909 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082F02AtanReduced : Rat := ((3743646532050000000000 : Rat) / 25787970977323624432909)
def q11EdgeS004G011082F02AtanRatio : Rat := ((-10813384849123624432909 : Rat) / 106895530441344497731636)
def q11EdgeS004G011082F02AtanDown : Rat := ((-111224878423 : Rat) / 1099511627776)
def q11EdgeS004G011082F02AtanUp : Rat := ((-55612439211 : Rat) / 549755813888)
def q11EdgeS004G011082F02AtanIndex : Nat := 1
theorem q11EdgeS004G011082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082F02AtanArgument = q11EdgeS004G011082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082F02AtanArgument = N3.frac (25787970977323624432909) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (25787970977323624432909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25787970977323624432909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082F02AtanMagnitude = N3.frac (25787970977323624432909) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25787970977323624432909 : Int) * 3743646532050000000000 = (25787970977323624432909 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082F02AtanArgument = q11EdgeS004G011082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082F02AtanMagnitude = q11EdgeS004G011082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G011082F02AtanMagnitude = N3.frac (25787970977323624432909) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (25787970977323624432909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22044324445273624432908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (25787970977323624432909 : Int) = (3743646532050000000000 : Int) * 1 * (25787970977323624432909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082F02AtanMagnitude) = N3.frac (3743646532050000000000) (25787970977323624432909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082F02AtanReduced = N3.frac (3743646532050000000000) (25787970977323624432909) := rfl
  have hInt14 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 25787970977323624432909 = (3743646532050000000000 : Int) * 25787970977323624432909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082F02AtanMagnitude) = q11EdgeS004G011082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082F02AtanIndex_exact : atIdx q11EdgeS004G011082F02AtanReduced = q11EdgeS004G011082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G011082F02AtanReduced = N3.frac (3743646532050000000000) (25787970977323624432909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (25787970977323624432909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25787970977323624432908 rfl
  have hInt12 : (1 : Int) * 25787970977323624432909 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4161201279076375567091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (25787970977323624432909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25787970977323624432908 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3743646532050000000000 : Int) * 8 < (3 : Int) * 25787970977323624432909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47414740675570873298726 rfl
  have hBridge25 : q11EdgeS004G011082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G011082F02AtanIndex]
theorem q11EdgeS004G011082F02AtanRatio_exact : (q11EdgeS004G011082F02AtanReduced - (q11EdgeS004G011082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082F02AtanReduced * ((q11EdgeS004G011082F02AtanIndex : Rat) / 4)) = q11EdgeS004G011082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G011082F02AtanReduced = N3.frac (3743646532050000000000) (25787970977323624432909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G011082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G011082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103151883909294497731636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 4 - (1 : Int) * 25787970977323624432909) * (103151883909294497731636 : Int) = (-10813384849123624432909 : Int) * 25787970977323624432909 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082F02AtanReduced - ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10813384849123624432909) (103151883909294497731636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (1 : Int) * (25787970977323624432909 : Int) = (935911633012500000000 : Int) * 25787970977323624432909 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082F02AtanReduced * ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (935911633012500000000) (25787970977323624432909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 25787970977323624432909 + (935911633012500000000 : Int) * 1) * (25787970977323624432909 : Int) = (26723882610336124432909 : Int) * 1 * 25787970977323624432909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082F02AtanReduced * ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26723882610336124432909) (25787970977323624432909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (103151883909294497731636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25787970977323624432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106895530441344497731636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26723882610336124432909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10813384849123624432909 : Int) * 25787970977323624432909 * (106895530441344497731636 : Int) = (-10813384849123624432909 : Int) * 103151883909294497731636 * (26723882610336124432909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F02AtanReduced - ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F02AtanReduced * ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10813384849123624432909) (106895530441344497731636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082F02AtanRatio = N3.frac (-10813384849123624432909) (106895530441344497731636) := rfl
  have hInt35 : (106895530441344497731636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (106895530441344497731636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10813384849123624432909 : Int) * 106895530441344497731636 = (-10813384849123624432909 : Int) * 106895530441344497731636 := rfl
  have hBridge38 : ((q11EdgeS004G011082F02AtanReduced - ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F02AtanReduced * ((q11EdgeS004G011082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082F02AtanDown_exact : rdn q11EdgeS004G011082F02AtanRatio = q11EdgeS004G011082F02AtanDown := by
  have hBridge1 : q11EdgeS004G011082F02AtanRatio = N3.frac (-10813384849123624432909) (106895530441344497731636) := rfl
  have hInt2 : 0 < (106895530441344497731636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111224878423 : Int) * 106895530441344497731636 ≤ (-10813384849123624432909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72384825576553888009644 rfl
  have hInt4 : (-10813384849123624432909 : Int) * 1099511627776 < ((-111224878423 : Int)+1) * 106895530441344497731636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34510704864790609721991 rfl
  have hBridge5 : (rdn q11EdgeS004G011082F02AtanRatio) = N3.frac (-111224878423) 1099511627776 := root129_rdn_cert (-111224878423 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111224878423 : Int) * 1099511627776 = (-111224878423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082F02AtanRatio) = q11EdgeS004G011082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082F02AtanUp_exact : rup q11EdgeS004G011082F02AtanRatio = q11EdgeS004G011082F02AtanUp := by
  have hBridge1 : q11EdgeS004G011082F02AtanRatio = N3.frac (-10813384849123624432909) (106895530441344497731636) := rfl
  have hInt2 : 0 < (106895530441344497731636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111224878422 : Int)-1) * 106895530441344497731636 < (-10813384849123624432909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72384825576553888009643 rfl
  have hInt4 : (-10813384849123624432909 : Int) * 1099511627776 ≤ (-111224878422 : Int) * 106895530441344497731636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34510704864790609721992 rfl
  have hBridge5 : (rup q11EdgeS004G011082F02AtanRatio) = N3.frac (-111224878422) 1099511627776 := root129_rup_cert (-111224878422 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F02AtanUp = N3.frac (-55612439211) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111224878422 : Int) * 549755813888 = (-55612439211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082F02AtanRatio) = q11EdgeS004G011082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082F02AtanH0 : Rat := ((8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G011082F02AtanH1 : Rat := ((2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G011082F02AtanH2 : Rat := ((1215545952284311036470433540191606344443185558047324179389979710199406831413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G011082F02AtanH3 : Rat := ((143546723296094342452660185549923452885487498170399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G011082F02AtanH4 : Rat := ((13186845253539020743065575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F02AtanP1 : Rat := ((12370973580211130966929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082F02AtanP2 : Rat := ((153040987322281807627641601756836374491691041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082F02AtanP3 : Rat := ((1893266010853374879109318921633754312186483006616166260362656583089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082F02AtanP4 : Rat := ((23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082F02AtanP5 : Rat := ((289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082F02AtanP6 : Rat := ((3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082F02AtanH6_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 6 0 = q11EdgeS004G011082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082F02AtanH5_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 5 1 = q11EdgeS004G011082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12370973580211130966929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH6)) = q11EdgeS004G011082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F02AtanDown ^ 2) 5 0 q11EdgeS004G011082F02AtanH6 q11EdgeS004G011082F02AtanH5 q11EdgeS004G011082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a2c08de468b8f4d : q11EdgeS004G011082F02AtanH4 = N3.frac (13186845253539020743065575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanH4_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 4 2 = q11EdgeS004G011082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH4 = N3.frac (13186845253539020743065575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a2c08de468b8f4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12370973580211130966929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12370973580211130966929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH5) = N3.frac (-12370973580211130966929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12370973580211130966929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13186845253539020743065575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH5)) = N3.frac (13186845253539020743065575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13186845253539020743065575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13186845253539020743065575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH5)) = q11EdgeS004G011082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F02AtanDown ^ 2) 4 1 q11EdgeS004G011082F02AtanH5 q11EdgeS004G011082F02AtanH4 q11EdgeS004G011082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ffb06ee123117bf : q11EdgeS004G011082F02AtanH3 = N3.frac (143546723296094342452660185549923452885487498170399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanH3_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 3 3 = q11EdgeS004G011082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH3 = N3.frac (143546723296094342452660185549923452885487498170399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ffb06ee123117bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F02AtanH4 = N3.frac (13186845253539020743065575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a2c08de468b8f4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12370973580211130966929 : Int) * (13186845253539020743065575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-163134114237863778500658984141223722921403369175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH4) = N3.frac (-163134114237863778500658984141223722921403369175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-163134114237863778500658984141223722921403369175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143546723296094342452660185549923452885487498170399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH4)) = N3.frac (143546723296094342452660185549923452885487498170399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143546723296094342452660185549923452885487498170399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143546723296094342452660185549923452885487498170399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH4)) = q11EdgeS004G011082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F02AtanDown ^ 2) 3 2 q11EdgeS004G011082F02AtanH4 q11EdgeS004G011082F02AtanH3 q11EdgeS004G011082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ecef7508b3f637a8 : q11EdgeS004G011082F02AtanH2 = N3.frac (1215545952284311036470433540191606344443185558047324179389979710199406831413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanH2_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 2 4 = q11EdgeS004G011082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH2 = N3.frac (1215545952284311036470433540191606344443185558047324179389979710199406831413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ecef7508b3f637a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F02AtanH3 = N3.frac (143546723296094342452660185549923452885487498170399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ffb06ee123117bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12370973580211130966929 : Int) * (143546723296094342452660185549923452885487498170399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1775812721421860786158325564647237405052156497495951717658677459275734671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH3) = N3.frac (-1775812721421860786158325564647237405052156497495951717658677459275734671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1775812721421860786158325564647237405052156497495951717658677459275734671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215545952284311036470433540191606344443185558047324179389979710199406831413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH3)) = N3.frac (1215545952284311036470433540191606344443185558047324179389979710199406831413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215545952284311036470433540191606344443185558047324179389979710199406831413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215545952284311036470433540191606344443185558047324179389979710199406831413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH3)) = q11EdgeS004G011082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F02AtanDown ^ 2) 2 3 q11EdgeS004G011082F02AtanH3 q11EdgeS004G011082F02AtanH2 q11EdgeS004G011082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f7fbda12285cc1fa : q11EdgeS004G011082F02AtanH1 = N3.frac (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanH1_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 1 5 = q11EdgeS004G011082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH1 = N3.frac (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7fbda12285cc1fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F02AtanH2 = N3.frac (1215545952284311036470433540191606344443185558047324179389979710199406831413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ecef7508b3f637a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12370973580211130966929 : Int) * (1215545952284311036470433540191606344443185558047324179389979710199406831413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15037486861241791872930568462302819041527514781073024605904119522748646312669829036258474781340677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH2) = N3.frac (-15037486861241791872930568462302819041527514781073024605904119522748646312669829036258474781340677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15037486861241791872930568462302819041527514781073024605904119522748646312669829036258474781340677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH2)) = N3.frac (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH2)) = q11EdgeS004G011082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F02AtanDown ^ 2) 1 4 q11EdgeS004G011082F02AtanH2 q11EdgeS004G011082F02AtanH1 q11EdgeS004G011082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c9c9ce788da4c6b : q11EdgeS004G011082F02AtanH0 = N3.frac (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanH0_exact : hsum (-q11EdgeS004G011082F02AtanDown ^ 2) 0 6 = q11EdgeS004G011082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge8 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (-12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F02AtanH0 = N3.frac (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c9c9ce788da4c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F02AtanH1 = N3.frac (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7fbda12285cc1fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12370973580211130966929 : Int) * (2452027539627409353293319502163529873324596208540860924682928937511915136963970006240262735630404603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30333967910680783098814613352915898019487245429661959731094603058211792923900039621436519891594320823688042764202882374187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH1) = N3.frac (-30333967910680783098814613352915898019487245429661959731094603058211792923900039621436519891594320823688042764202882374187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30333967910680783098814613352915898019487245429661959731094603058211792923900039621436519891594320823688042764202882374187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH1)) = N3.frac (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F02AtanDown ^ 2)) * q11EdgeS004G011082F02AtanH1)) = q11EdgeS004G011082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F02AtanDown ^ 2) 0 5 q11EdgeS004G011082F02AtanH1 q11EdgeS004G011082F02AtanH0 q11EdgeS004G011082F02AtanH1_exact hBridge33
theorem q11EdgeS004G011082F02AtanP0_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1fc5e30c7dfff40 : q11EdgeS004G011082F02AtanP1 = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanP1_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP1 = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1fc5e30c7dfff40
  have hBridge2 : q11EdgeS004G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge10 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12370973580211130966929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02AtanP0 * (q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12370973580211130966929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12370973580211130966929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F02AtanP0 * (q11EdgeS004G011082F02AtanDown ^ 2)) = q11EdgeS004G011082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02AtanDown ^ 2) 0 q11EdgeS004G011082F02AtanP0 q11EdgeS004G011082F02AtanP1 q11EdgeS004G011082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a82ea09427a6ed6b : q11EdgeS004G011082F02AtanP2 = N3.frac (153040987322281807627641601756836374491691041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanP2_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP2 = N3.frac (153040987322281807627641601756836374491691041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a82ea09427a6ed6b
  have hBridge2 : q11EdgeS004G011082F02AtanP1 = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1fc5e30c7dfff40
  have hBridge3 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge10 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12370973580211130966929 : Int) * (12370973580211130966929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (153040987322281807627641601756836374491691041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02AtanP1 * (q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (153040987322281807627641601756836374491691041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153040987322281807627641601756836374491691041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (153040987322281807627641601756836374491691041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F02AtanP1 * (q11EdgeS004G011082F02AtanDown ^ 2)) = q11EdgeS004G011082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02AtanDown ^ 2) 1 q11EdgeS004G011082F02AtanP1 q11EdgeS004G011082F02AtanP2 q11EdgeS004G011082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_515f114bc6cfcc96 : q11EdgeS004G011082F02AtanP3 = N3.frac (1893266010853374879109318921633754312186483006616166260362656583089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanP3_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP3 = N3.frac (1893266010853374879109318921633754312186483006616166260362656583089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_515f114bc6cfcc96
  have hBridge2 : q11EdgeS004G011082F02AtanP2 = N3.frac (153040987322281807627641601756836374491691041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a82ea09427a6ed6b
  have hBridge3 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge10 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153040987322281807627641601756836374491691041 : Int) * (12370973580211130966929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1893266010853374879109318921633754312186483006616166260362656583089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02AtanP2 * (q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (1893266010853374879109318921633754312186483006616166260362656583089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1893266010853374879109318921633754312186483006616166260362656583089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1893266010853374879109318921633754312186483006616166260362656583089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F02AtanP2 * (q11EdgeS004G011082F02AtanDown ^ 2)) = q11EdgeS004G011082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02AtanDown ^ 2) 2 q11EdgeS004G011082F02AtanP2 q11EdgeS004G011082F02AtanP3 q11EdgeS004G011082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1cc381805f2bd68 : q11EdgeS004G011082F02AtanP4 = N3.frac (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanP4_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP4 = N3.frac (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1cc381805f2bd68
  have hBridge2 : q11EdgeS004G011082F02AtanP3 = N3.frac (1893266010853374879109318921633754312186483006616166260362656583089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_515f114bc6cfcc96
  have hBridge3 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge10 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1893266010853374879109318921633754312186483006616166260362656583089 : Int) * (12370973580211130966929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02AtanP3 * (q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F02AtanP3 * (q11EdgeS004G011082F02AtanDown ^ 2)) = q11EdgeS004G011082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02AtanDown ^ 2) 3 q11EdgeS004G011082F02AtanP3 q11EdgeS004G011082F02AtanP4 q11EdgeS004G011082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3186a3f72fde3df : q11EdgeS004G011082F02AtanP5 = N3.frac (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanP5_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP5 = N3.frac (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3186a3f72fde3df
  have hBridge2 : q11EdgeS004G011082F02AtanP4 = N3.frac (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1cc381805f2bd68
  have hBridge3 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge10 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23421543800578820966822361957994534018489223432303913493184524094920487439210747799663681 : Int) * (12370973580211130966929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02AtanP4 * (q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F02AtanP4 * (q11EdgeS004G011082F02AtanDown ^ 2)) = q11EdgeS004G011082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02AtanDown ^ 2) 4 q11EdgeS004G011082F02AtanP4 q11EdgeS004G011082F02AtanP5 q11EdgeS004G011082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_831462cb5690c653 : q11EdgeS004G011082F02AtanP6 = N3.frac (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanP6_exact : (q11EdgeS004G011082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G011082F02AtanP6 = N3.frac (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_831462cb5690c653
  have hBridge2 : q11EdgeS004G011082F02AtanP5 = N3.frac (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3186a3f72fde3df
  have hBridge3 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111224878423 : Int) * (-111224878423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12370973580211130966929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F02AtanDown ^ 2) = (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanDown) := pow_two q11EdgeS004G011082F02AtanDown
  have hBridge10 : (q11EdgeS004G011082F02AtanDown ^ 2) = N3.frac (12370973580211130966929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (289747299564718396077695628356151434035912426244769046061819907073141580934777278172095094828100132150533405649 : Int) * (12370973580211130966929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F02AtanP5 * (q11EdgeS004G011082F02AtanDown ^ 2)) = N3.frac (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F02AtanP5 * (q11EdgeS004G011082F02AtanDown ^ 2)) = q11EdgeS004G011082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F02AtanDown ^ 2) 5 q11EdgeS004G011082F02AtanP5 q11EdgeS004G011082F02AtanP6 q11EdgeS004G011082F02AtanP5_exact hBridge19
def q11EdgeS004G011082F02AtanSeries : QI := ⟨((-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167 : Rat) / (45045 * 2 ^ 520)), ((-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G011082F02AtanShifted : QI := ⟨((2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082F02AtanPositive : QI := ⟨((21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082F02AtanValue : QI := ⟨((784299869635 : Rat) / 549755813888), ((196074967409 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_27e45c319aae3704 : q11EdgeS004G011082F02AtanSeries.lo = N3.frac (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90824c9487a581de : q11EdgeS004G011082F02AtanSeries.hi = N3.frac (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanSeries_exact : atser q11EdgeS004G011082F02AtanRatio = q11EdgeS004G011082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082F02AtanRatio q11EdgeS004G011082F02AtanDown q11EdgeS004G011082F02AtanUp q11EdgeS004G011082F02AtanH0 q11EdgeS004G011082F02AtanP6 q11EdgeS004G011082F02AtanSeries
    q11EdgeS004G011082F02AtanDown_exact q11EdgeS004G011082F02AtanUp_exact q11EdgeS004G011082F02AtanH0_exact q11EdgeS004G011082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F02AtanDown = N3.frac (-111224878423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082F02AtanUp = N3.frac (-55612439211) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082F02AtanH0 = N3.frac (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c9c9ce788da4c6b
  have hBridge7 : q11EdgeS004G011082F02AtanP6 = N3.frac (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_831462cb5690c653
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111224878423 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111224878422 rfl
  have hBridge11 : q11EdgeS004G011082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-111224878423 : Int) * (8917161859660457480058945317637520246532943326723597512227140067355132217364454699770284629224083265101716448121367182173653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-991810243718946971280117139827838307003827608779181300222648909952566612041451883463640873913554293984567290670918451585806647798789219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanH0) = N3.frac (-991810243718946971280117139827838307003827608779181300222648909952566612041451883463640873913554293984567290670918451585806647798789219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082F02AtanDown) = N3.frac (111224878423) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111224878423) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111224878423 : Int) * (3584456187852651405539313861452926099962375879320888633496401602243210601833374719759774349789754619465552072132176551537788760781921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) = N3.frac (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) / (13 : Rat)) = N3.frac (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-991810243718946971280117139827838307003827608779181300222648909952566612041451883463640873913554293984567290670918451585806647798789219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanH0) - (((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) / (13 : Rat))) = N3.frac (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-991810243718946971280117139827838307003827608779181300222648909952566612041451883463640873913554293984567290670918451585806647798789219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (398680703706481202019310252986940371605918802051693558064959873617483503266101764109082597821279333161058658459477063331161948608224993641390583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15587325153270088671610062759595219182460036624895767747143868300722952911291676925268888921565833979628225526769618299478312830123710873946747498867460041344977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanH0) + (((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) / (13 : Rat))) = N3.frac (-15587325153270088671610062759595219182460036624895767747143868300722952911291676925268888921565833979628225526769618299478312830123710873946747498867460041344977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55612439211 : Int) * 1099511627776 - (-111224878423 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G011082F02AtanUp - q11EdgeS004G011082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15587325153270088671610062759595219182460036624895767747143868300722952911291676925268888921565833979628225526769618299478312830123710873946747498867460041344977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanH0) + (((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F02AtanUp - q11EdgeS004G011082F02AtanDown)) = N3.frac (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082F02AtanSeries.lo = N3.frac (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27e45c319aae3704
  have hBridge53 : q11EdgeS004G011082F02AtanSeries.hi = N3.frac (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90824c9487a581de
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanH0) - (((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) / (13 : Rat))) = q11EdgeS004G011082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082F02AtanDown * q11EdgeS004G011082F02AtanH0) + (((-q11EdgeS004G011082F02AtanDown) * q11EdgeS004G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F02AtanUp - q11EdgeS004G011082F02AtanDown)) = q11EdgeS004G011082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f995c020279667f5 : q11EdgeS004G011082F02AtanShifted.lo = N3.frac (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_444cde45d162774a : q11EdgeS004G011082F02AtanShifted.hi = N3.frac (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanShifted_exact : atanS q11EdgeS004G011082F02AtanReduced = q11EdgeS004G011082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082F02AtanReduced q11EdgeS004G011082F02AtanRatio q11EdgeS004G011082F02AtanIndex q11EdgeS004G011082F02AtanSeries q11EdgeS004G011082F02AtanShifted
    q11EdgeS004G011082F02AtanIndex_exact q11EdgeS004G011082F02AtanRatio_exact q11EdgeS004G011082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082F02AtanSeries.lo = N3.frac (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27e45c319aae3704
  have hBridge9 : q11EdgeS004G011082F02AtanSeries.hi = N3.frac (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90824c9487a581de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15587325153272851528886748674325213002513236121670996764442086537080343083215846085946523006791109922031126992548424435981437006172595826250602498073394878085167 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G011082F02AtanSeries.lo) = N3.frac (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15587325153129469508161078889532635135244003448653322143807524675232502186045352055293752579207514791215730530928723895365949068795385419882273958055838200367057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G011082F02AtanSeries.hi) = N3.frac (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082F02AtanShifted.lo = N3.frac (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f995c020279667f5
  have hBridge21 : q11EdgeS004G011082F02AtanShifted.hi = N3.frac (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_444cde45d162774a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G011082F02AtanSeries.lo) = q11EdgeS004G011082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G011082F02AtanSeries.hi) = q11EdgeS004G011082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c9cc92ed32490ce : q11EdgeS004G011082F02AtanPositive.lo = N3.frac (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89f86ae150448ff0 : q11EdgeS004G011082F02AtanPositive.hi = N3.frac (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F02AtanPositive_exact : atanP q11EdgeS004G011082F02AtanMagnitude = q11EdgeS004G011082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082F02AtanMagnitude q11EdgeS004G011082F02AtanReduced q11EdgeS004G011082F02AtanShifted q11EdgeS004G011082F02AtanPositive
    q11EdgeS004G011082F02AtanReduced_exact q11EdgeS004G011082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F02AtanMagnitude = N3.frac (25787970977323624432909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (25787970977323624432909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22044324445273624432908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082F02AtanShifted.lo = N3.frac (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f995c020279667f5
  have hBridge24 : q11EdgeS004G011082F02AtanShifted.hi = N3.frac (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_444cde45d162774a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2125684280411230681597493293949457081493896505840948893414275398304084735278382574056959323193410599072442849831881536674715678542497423907102536677275373774829877739764566783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F02AtanShifted.hi) = N3.frac (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2125684280397556706507953327805547514435276778275918225336190111692261072583769342667743546723250825466785543100343168350012438174241840943291549207887946069194101496137659649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F02AtanShifted.lo) = N3.frac (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082F02AtanPositive.lo = N3.frac (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c9cc92ed32490ce
  have hBridge46 : q11EdgeS004G011082F02AtanPositive.hi = N3.frac (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f86ae150448ff0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F02AtanShifted.hi) = q11EdgeS004G011082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F02AtanShifted.lo) = q11EdgeS004G011082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082F02AtanValue_exact : atanI q11EdgeS004G011082F02AtanArgument = q11EdgeS004G011082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082F02AtanArgument q11EdgeS004G011082F02AtanMagnitude q11EdgeS004G011082F02AtanPositive q11EdgeS004G011082F02AtanValue
    q11EdgeS004G011082F02AtanMagnitude_exact q11EdgeS004G011082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F02AtanArgument = N3.frac (25787970977323624432909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (25787970977323624432909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25787970977323624432909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F02AtanPositive.lo = N3.frac (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c9cc92ed32490ce
  have hBridge10 : q11EdgeS004G011082F02AtanPositive.hi = N3.frac (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f86ae150448ff0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568599739270 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1621258924010157305381447985193025261440534638198680509955433106569306848915960638459397819689217678773963271220474793448412765657918002499219511881581788872957197164899991552 rfl
  have hInt13 : (21035688698049266248375475333915941375435536308090977664473506928368532418906319078551646624506476752414233976165971557735513536917234671500001235301339570368655041992381445377 : Int) * 1099511627776 < ((1568599739270 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13123729069258013748092965004166895119719329458202304834272052861019727836988895894012292311192817597112205797432119546412606366453022750509498840644762403127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G011082F02AtanPositive.lo) = N3.frac (1568599739270) 1099511627776 := root129_rdn_cert (1568599739270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568599739272 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1910965620671978527884285366475792778579218428808212799213616251418246501835169833331708304167563531929573259988653350824662824016577120138507057364906330013317128443444330495 rfl
  have hInt17 : (21035688698062940223538740240026191797761528100602807934457391535462361008322069739778807574406160808682249733551920102439647622628753226163117318431281701839334409998640073471 : Int) * 1099511627776 ≤ (1568599739272 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12834022372596192525590127622884127602580645667592772545013869716170788184069686699139981826714471743956595808663940989036356308094363632870211295161437861986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G011082F02AtanPositive.hi) = N3.frac (1568599739272) 1099511627776 := root129_rup_cert (1568599739272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082F02AtanValue.lo = N3.frac (784299869635) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G011082F02AtanValue.hi = N3.frac (196074967409) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568599739270 : Int) * 549755813888 = (784299869635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082F02AtanPositive.lo) = q11EdgeS004G011082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568599739272 : Int) * 137438953472 = (196074967409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082F02AtanPositive.hi) = q11EdgeS004G011082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082F02 : EV := ⟨⟨((3875363865993 : Rat) / 1099511627776), ((968840967115 : Rat) / 274877906944)⟩, ⟨((1703511186381 : Rat) / 1099511627776), ((851755593455 : Rat) / 549755813888)⟩, ⟨((784299869635 : Rat) / 549755813888), ((196074967409 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G011082F02AtU_exact : edge q11EdgeS004G011082F02U q11EdgeS004G011082Y = q11EdgeS004G011082F02 := by
  refine q11Edge082_exact q11EdgeS004G011082F02U q11EdgeS004G011082Y q11EdgeS004G011082F02LogArgument q11EdgeS004G011082F02AtanArgument q11EdgeS004G011082F02LogValue q11EdgeS004G011082F02AtanValue q11EdgeS004G011082F02
    q11EdgeS004G011082F02LogArgument_exact q11EdgeS004G011082F02AtanArgument_exact q11EdgeS004G011082F02LogValue_exact q11EdgeS004G011082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F02U = N3.frac (25787970977323624432909) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (25787970977323624432909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25787970977323624432909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082F02LogValue.lo = N3.frac (1703511186381) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G011082F02LogValue.hi = N3.frac (851755593455) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1703511186381 : Int) * (1099511627776 : Int) = (1703511186381 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) = N3.frac (1703511186381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (851755593455 : Int) * (549755813888 : Int) = (851755593455 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) = N3.frac (851755593455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082F02AtanValue.lo = N3.frac (784299869635) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G011082F02AtanValue.hi = N3.frac (196074967409) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1703511186381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (603999558605 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) - (1 : Rat)) = N3.frac (603999558605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25787970977323624432909 : Int) * (603999558605 : Int) * (1217049690055046036613146607616000 : Int) = (3115184617524403924343165887226389 : Int) * 5534501224497244205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) - (1 : Rat))) = N3.frac (3115184617524403924343165887226389) (1217049690055046036613146607616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (784299869635 : Int) * (4754100351777523580520103936 : Int) = (4587721073509898202033984375 : Int) * 1106900244899448841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.lo) = N3.frac (4587721073509898202033984375) (4754100351777523580520103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3115184617524403924343165887226389 : Int) * 4754100351777523580520103936 + (4587721073509898202033984375 : Int) * 1217049690055046036613146607616000) * (1217049690055046036613146607616000 : Int) = (4289641212342937864063865887226389 : Int) * 1217049690055046036613146607616000 * 4754100351777523580520103936 := rfl
  have hBridge57 : ((q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.lo)) = N3.frac (4289641212342937864063865887226389) (1217049690055046036613146607616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((851755593455 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (301999779567 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) - (1 : Rat)) = N3.frac (301999779567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25787970977323624432909 : Int) * (301999779567 : Int) * (3042624225137615091532866519040000 : Int) = (7787961550631928134360013380570403 : Int) * 5534501224497244205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) - (1 : Rat))) = N3.frac (7787961550631928134360013380570403) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1188525087944380895130025984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (196074967409 : Int) * (1188525087944380895130025984 : Int) = (1146930268378936912435078125 : Int) * 1106900244899448841 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.hi) = N3.frac (1146930268378936912435078125) (1188525087944380895130025984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1188525087944380895130025984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7787961550631928134360013380570403 : Int) * 1188525087944380895130025984 + (1146930268378936912435078125 : Int) * 3042624225137615091532866519040000) * (3042624225137615091532866519040000 : Int) = (10724103037682006630193813380570403 : Int) * 3042624225137615091532866519040000 * 1188525087944380895130025984 := rfl
  have hBridge77 : ((q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.hi)) = N3.frac (10724103037682006630193813380570403) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1217049690055046036613146607616000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3875363865993 : Int) * 1217049690055046036613146607616000 ≤ (4289641212342937864063865887226389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892060228169734628410638009892864 rfl
  have hInt80 : (4289641212342937864063865887226389 : Int) * 1099511627776 < ((3875363865993 : Int)+1) * 1217049690055046036613146607616000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324989461885311408202508597723135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.lo))) = N3.frac (3875363865993) 1099511627776 := root129_rdn_cert (3875363865993 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3042624225137615091532866519040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3875363868460 : Int)-1) * 3042624225137615091532866519040000 < (10724103037682006630193813380570403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2914003074275251067597394938953727 rfl
  have hInt84 : (10724103037682006630193813380570403 : Int) * 1099511627776 ≤ (3875363868460 : Int) * 3042624225137615091532866519040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128621150862364023935471580086272 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.hi))) = N3.frac (3875363868460) 1099511627776 := root129_rup_cert (3875363868460 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082F02.g.lo = N3.frac (3875363865993) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3875363865993 : Int) * 1099511627776 = (3875363865993 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.lo))) = q11EdgeS004G011082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082F02.g.hi = N3.frac (968840967115) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3875363868460 : Int) * 274877906944 = (968840967115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F02AtanValue.hi))) = q11EdgeS004G011082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082F02.l.lo = N3.frac (1703511186381) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1703511186381 : Int) * 1099511627776 = (1703511186381 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.lo) = q11EdgeS004G011082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082F02.l.hi = N3.frac (851755593455) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (851755593455 : Int) * 549755813888 = (851755593455 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F02LogValue.hi) = q11EdgeS004G011082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082F02.a.lo = N3.frac (784299869635) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (784299869635 : Int) * 549755813888 = (784299869635 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G011082F02AtanValue.lo = q11EdgeS004G011082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082F02.a.hi = N3.frac (196074967409) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (196074967409 : Int) * 137438953472 = (196074967409 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G011082F02AtanValue.hi = q11EdgeS004G011082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082F02_exact : edge (q11EdgeS004G011082X + frequencyEdge 2) q11EdgeS004G011082Y = q11EdgeS004G011082F02 := by
  rw [q11EdgeS004G011082F02U_exact]
  exact q11EdgeS004G011082F02AtU_exact

end Li2Lean.P0.Q11Data
end
