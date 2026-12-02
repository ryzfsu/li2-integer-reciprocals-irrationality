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
def q11EdgeS004G011082F04U : Rat := ((36856973426318112842909 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082F04LogArgument : Rat := ((1372451379505249522348436346853291646111582281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082F04AtanArgument : Rat := ((36856973426318112842909 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082F04U_exact : q11EdgeS004G011082X + frequencyEdge 4 = q11EdgeS004G011082F04U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 2 + (9 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (36856973426318112842909 : Int) * 5534501224497244205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G011082X + frequencyEdge 4) = N3.frac (36856973426318112842909) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082F04U = N3.frac (36856973426318112842909) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36856973426318112842909 : Int) * 5534501224497244205000 = (36856973426318112842909 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X + frequencyEdge 4) = q11EdgeS004G011082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082F04LogArgument_exact : q11EdgeS004G011082F04U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082F04LogArgument := by
  have hBridge1 : q11EdgeS004G011082F04U = N3.frac (36856973426318112842909) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36856973426318112842909 : Int) * (36856973426318112842909 : Int) * (30630703803961495498646065639406082025000000 : Int) = (1358436490148319530671233846853291646111582281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082F04U * q11EdgeS004G011082F04U) = N3.frac (1358436490148319530671233846853291646111582281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04U ^ 2) = (q11EdgeS004G011082F04U * q11EdgeS004G011082F04U) := pow_two q11EdgeS004G011082F04U
  have hBridge8 : (q11EdgeS004G011082F04U ^ 2) = N3.frac (1358436490148319530671233846853291646111582281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1358436490148319530671233846853291646111582281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (1372451379505249522348436346853291646111582281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082F04U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (1372451379505249522348436346853291646111582281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082F04LogArgument = N3.frac (1372451379505249522348436346853291646111582281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1372451379505249522348436346853291646111582281 : Int) * 30630703803961495498646065639406082025000000 = (1372451379505249522348436346853291646111582281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082F04U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082F04AtanArgument_exact : q11EdgeS004G011082F04U / q11EdgeS004G011082Y = q11EdgeS004G011082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G011082F04U = N3.frac (36856973426318112842909) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36856973426318112842909 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (36856973426318112842909 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082F04U / q11EdgeS004G011082Y) = N3.frac (36856973426318112842909) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082F04AtanArgument = N3.frac (36856973426318112842909) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36856973426318112842909 : Int) * 3743646532050000000000 = (36856973426318112842909 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082F04U / q11EdgeS004G011082Y) = q11EdgeS004G011082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082F04LogK : Int := 6
def q11EdgeS004G011082F04LogDown : Rat := ((769767985489 : Rat) / 1099511627776)
def q11EdgeS004G011082F04LogUp : Rat := ((384883992745 : Rat) / 549755813888)
def q11EdgeS004G011082F04LogY : Rat := ((-329743642287 : Rat) / 1869279613265)
theorem q11EdgeS004G011082F04LogK_exact : logRed q11EdgeS004G011082F04LogArgument = q11EdgeS004G011082F04LogK := by
  have hBridge1 : q11EdgeS004G011082F04LogArgument = N3.frac (1372451379505249522348436346853291646111582281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (824647071817965071482679672364271704824121 : Int) * 1372451379505249522348436346853291646111582281 + (-36949461513031104855352101305027090534223605 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082F04LogArgument.num = (1372451379505249522348436346853291646111582281 : Int) ∧ q11EdgeS004G011082F04LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (824647071817965071482679672364271704824121) (-36949461513031104855352101305027090534223605) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1372451379505249522348436346853291646111582281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1372451379505249522348436346853291646111582281 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1372451379505249522348436346853291646111582281 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1372451379505249522348436346853291646111582281 : Int) * 1 * (980182521726767855956674100460994624800000000 : Int) = (1372451379505249522348436346853291646111582281 : Int) * 30630703803961495498646065639406082025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082F04LogArgument / pow2z (5 : Int)) = N3.frac (1372451379505249522348436346853291646111582281) (980182521726767855956674100460994624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (980182521726767855956674100460994624800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980182521726767855956674100460994624799999999 rfl
  have hInt41 : (4 : Int) * 980182521726767855956674100460994624800000000 < (1372451379505249522348436346853291646111582281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196624051608677143218612638715896439134746842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G011082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G011082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1372451379505249522348436346853291646111582281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G011082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G011082F04LogDown_exact : rdn (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK) = q11EdgeS004G011082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogArgument = N3.frac (1372451379505249522348436346853291646111582281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1960365043453535711913348200921989249600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1372451379505249522348436346853291646111582281 : Int) * 1 * (1960365043453535711913348200921989249600000000 : Int) = (1372451379505249522348436346853291646111582281 : Int) * 30630703803961495498646065639406082025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK) = N3.frac (1372451379505249522348436346853291646111582281) (1960365043453535711913348200921989249600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1960365043453535711913348200921989249600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (769767985489 : Int) * 1960365043453535711913348200921989249600000000 ≤ (1372451379505249522348436346853291646111582281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 949495520518235624263556172701575654869037056 rfl
  have hInt18 : (1372451379505249522348436346853291646111582281 : Int) * 1099511627776 < ((769767985489 : Int)+1) * 1960365043453535711913348200921989249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010869522935300087649792028220413594730962943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK)) = N3.frac (769767985489) 1099511627776 := root129_rdn_cert (769767985489 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F04LogDown = N3.frac (769767985489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (769767985489 : Int) * 1099511627776 = (769767985489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK)) = q11EdgeS004G011082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F04LogUp_exact : rup (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK) = q11EdgeS004G011082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogArgument = N3.frac (1372451379505249522348436346853291646111582281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1960365043453535711913348200921989249600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1372451379505249522348436346853291646111582281 : Int) * 1 * (1960365043453535711913348200921989249600000000 : Int) = (1372451379505249522348436346853291646111582281 : Int) * 30630703803961495498646065639406082025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK) = N3.frac (1372451379505249522348436346853291646111582281) (1960365043453535711913348200921989249600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1960365043453535711913348200921989249600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((769767985490 : Int)-1) * 1960365043453535711913348200921989249600000000 < (1372451379505249522348436346853291646111582281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949495520518235624263556172701575654869037055 rfl
  have hInt18 : (1372451379505249522348436346853291646111582281 : Int) * 1099511627776 ≤ (769767985490 : Int) * 1960365043453535711913348200921989249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1010869522935300087649792028220413594730962944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK)) = N3.frac (769767985490) 1099511627776 := root129_rup_cert (769767985490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F04LogUp = N3.frac (384883992745) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (769767985490 : Int) * 549755813888 = (384883992745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082F04LogArgument / pow2z q11EdgeS004G011082F04LogK)) = q11EdgeS004G011082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F04LogY_exact : logCoordinate q11EdgeS004G011082F04LogDown = q11EdgeS004G011082F04LogY := by
  have hBridge1 : q11EdgeS004G011082F04LogDown = N3.frac (769767985489) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((769767985489 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-329743642287 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082F04LogDown - (1 : Rat)) = N3.frac (-329743642287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((769767985489 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1869279613265 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082F04LogDown + (1 : Rat)) = N3.frac (1869279613265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-329743642287 : Int) * 1099511627776 * (1869279613265 : Int) = (-329743642287 : Int) * 1099511627776 * (1869279613265 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082F04LogDown - (1 : Rat)) / (q11EdgeS004G011082F04LogDown + (1 : Rat))) = N3.frac (-329743642287) (1869279613265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082F04LogDown = ((q11EdgeS004G011082F04LogDown - (1 : Rat)) / (q11EdgeS004G011082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082F04LogDown = N3.frac (-329743642287) (1869279613265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt23 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-329743642287 : Int) * 1869279613265 = (-329743642287 : Int) * 1869279613265 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082F04LogDown = q11EdgeS004G011082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082F04LogH0 : Rat := ((40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868 : Rat) / 40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125)
def q11EdgeS004G011082F04LogH1 : Rat := ((11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941 : Rat) / 34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375)
def q11EdgeS004G011082F04LogH2 : Rat := ((671966910394447277565429060362912441313826496043731192538051849946750936288 : Rat) / 3285007323968686018793467359073978664376379494824437649867110189195602078125)
def q11EdgeS004G011082F04LogH3 : Rat := ((137637504894564811984123756953762169867357783630327 : Rat) / 940129765594603456373307608033120282660834417898125)
def q11EdgeS004G011082F04LogH4 : Rat := ((39414846824907900734875796 : Rat) / 345926420984246648432062275)
def q11EdgeS004G011082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F04LogP1 : Rat := ((108730869628697014590369 : Rat) / 3494206272568147963960225)
def q11EdgeS004G011082F04LogP2 : Rat := ((11822402010212706863492936956164651264867556161 : Rat) / 12209477475254590342510488416014549125465382050625)
def q11EdgeS004G011082F04LogP3 : Rat := ((1285460051670483341217757372908578051835425391739358575486597517213409 : Rat) / 42662432778814104140174900767194528108784149283434255193079353106436390625)
def q11EdgeS004G011082F04LogP4 : Rat := ((139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921 : Rat) / 149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625)
def q11EdgeS004G011082F04LogP5 : Rat := ((15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849 : Rat) / 520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625)
def q11EdgeS004G011082F04LogP6 : Rat := ((1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281 : Rat) / 1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625)
theorem q11EdgeS004G011082F04LogH6_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 6 0 = q11EdgeS004G011082F04LogH6 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082F04LogH5_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 5 1 = q11EdgeS004G011082F04LogH5 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108730869628697014590369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3494206272568147963960225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH6)) = q11EdgeS004G011082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 5 0 q11EdgeS004G011082F04LogH6 q11EdgeS004G011082F04LogH5 q11EdgeS004G011082F04LogH6_exact hBridge32
theorem q11EdgeS004G011082F04LogH4_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 4 2 = q11EdgeS004G011082F04LogH4 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH4 = N3.frac (39414846824907900734875796) (345926420984246648432062275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38436268998249627603562475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108730869628697014590369 : Int) * (1 : Int) * (38436268998249627603562475 : Int) = (108730869628697014590369 : Int) * 3494206272568147963960225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH5) = N3.frac (108730869628697014590369) (38436268998249627603562475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38436268998249627603562475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345926420984246648432062275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38436268998249627603562475 + (108730869628697014590369 : Int) * 9) * (345926420984246648432062275 : Int) = (39414846824907900734875796 : Int) * 9 * 38436268998249627603562475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH5)) = N3.frac (39414846824907900734875796) (345926420984246648432062275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345926420984246648432062275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345926420984246648432062275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39414846824907900734875796 : Int) * 345926420984246648432062275 = (39414846824907900734875796 : Int) * 345926420984246648432062275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH5)) = q11EdgeS004G011082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 4 1 q11EdgeS004G011082F04LogH5 q11EdgeS004G011082F04LogH4 q11EdgeS004G011082F04LogH5_exact hBridge32
theorem q11EdgeS004G011082F04LogH3_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 3 3 = q11EdgeS004G011082F04LogH3 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH3 = N3.frac (137637504894564811984123756953762169867357783630327) (940129765594603456373307608033120282660834417898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F04LogH4 = N3.frac (39414846824907900734875796) (345926420984246648432062275) := rfl
  have hInt19 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345926420984246648432062275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134304252227800493767615372576160040380119202556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108730869628697014590369 : Int) * (39414846824907900734875796 : Int) * (134304252227800493767615372576160040380119202556875 : Int) = (476178952394902602358340625371732783891225867636 : Int) * 3494206272568147963960225 * 345926420984246648432062275 := rfl
  have hBridge23 : ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH4) = N3.frac (476178952394902602358340625371732783891225867636) (134304252227800493767615372576160040380119202556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134304252227800493767615372576160040380119202556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (940129765594603456373307608033120282660834417898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134304252227800493767615372576160040380119202556875 + (476178952394902602358340625371732783891225867636 : Int) * 7) * (940129765594603456373307608033120282660834417898125 : Int) = (137637504894564811984123756953762169867357783630327 : Int) * 7 * 134304252227800493767615372576160040380119202556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH4)) = N3.frac (137637504894564811984123756953762169867357783630327) (940129765594603456373307608033120282660834417898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (940129765594603456373307608033120282660834417898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (940129765594603456373307608033120282660834417898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137637504894564811984123756953762169867357783630327 : Int) * 940129765594603456373307608033120282660834417898125 = (137637504894564811984123756953762169867357783630327 : Int) * 940129765594603456373307608033120282660834417898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH4)) = q11EdgeS004G011082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 3 2 q11EdgeS004G011082F04LogH4 q11EdgeS004G011082F04LogH3 q11EdgeS004G011082F04LogH4_exact hBridge32
theorem q11EdgeS004G011082F04LogH2_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 2 4 = q11EdgeS004G011082F04LogH2 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH2 = N3.frac (671966910394447277565429060362912441313826496043731192538051849946750936288) (3285007323968686018793467359073978664376379494824437649867110189195602078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F04LogH3 = N3.frac (137637504894564811984123756953762169867357783630327) (940129765594603456373307608033120282660834417898125) := rfl
  have hInt19 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (940129765594603456373307608033120282660834417898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108730869628697014590369 : Int) * (137637504894564811984123756953762169867357783630327 : Int) * (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) = (14965445600710073806735588548116708438550597078843662564629812107630520663 : Int) * 3494206272568147963960225 * 940129765594603456373307608033120282660834417898125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH3) = N3.frac (14965445600710073806735588548116708438550597078843662564629812107630520663) (3285007323968686018793467359073978664376379494824437649867110189195602078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3285007323968686018793467359073978664376379494824437649867110189195602078125 + (14965445600710073806735588548116708438550597078843662564629812107630520663 : Int) * 5) * (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) = (671966910394447277565429060362912441313826496043731192538051849946750936288 : Int) * 5 * 3285007323968686018793467359073978664376379494824437649867110189195602078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH3)) = N3.frac (671966910394447277565429060362912441313826496043731192538051849946750936288) (3285007323968686018793467359073978664376379494824437649867110189195602078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (671966910394447277565429060362912441313826496043731192538051849946750936288 : Int) * 3285007323968686018793467359073978664376379494824437649867110189195602078125 = (671966910394447277565429060362912441313826496043731192538051849946750936288 : Int) * 3285007323968686018793467359073978664376379494824437649867110189195602078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH3)) = q11EdgeS004G011082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 2 3 q11EdgeS004G011082F04LogH3 q11EdgeS004G011082F04LogH2 q11EdgeS004G011082F04LogH3_exact hBridge32
theorem q11EdgeS004G011082F04LogH1_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 1 5 = q11EdgeS004G011082F04LogH1 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH1 = N3.frac (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941) (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F04LogH2 = N3.frac (671966910394447277565429060362912441313826496043731192538051849946750936288) (3285007323968686018793467359073978664376379494824437649867110189195602078125) := rfl
  have hInt19 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3285007323968686018793467359073978664376379494824437649867110189195602078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11478493196843688841174079713725492091218955938805453413338878683412680933232280810665632614842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108730869628697014590369 : Int) * (671966910394447277565429060362912441313826496043731192538051849946750936288 : Int) * (11478493196843688841174079713725492091218955938805453413338878683412680933232280810665632614842578125 : Int) = (73063546528896975732876304599586809802977453764905164609847742021941652875353379519183247537410272 : Int) * 3494206272568147963960225 * 3285007323968686018793467359073978664376379494824437649867110189195602078125 := rfl
  have hBridge23 : ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH2) = N3.frac (73063546528896975732876304599586809802977453764905164609847742021941652875353379519183247537410272) (11478493196843688841174079713725492091218955938805453413338878683412680933232280810665632614842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11478493196843688841174079713725492091218955938805453413338878683412680933232280810665632614842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11478493196843688841174079713725492091218955938805453413338878683412680933232280810665632614842578125 + (73063546528896975732876304599586809802977453764905164609847742021941652875353379519183247537410272 : Int) * 3) * (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 : Int) = (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941 : Int) * 3 * 11478493196843688841174079713725492091218955938805453413338878683412680933232280810665632614842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH2)) = N3.frac (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941) (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941 : Int) * 34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 = (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941 : Int) * 34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH2)) = q11EdgeS004G011082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 1 4 q11EdgeS004G011082F04LogH2 q11EdgeS004G011082F04LogH1 q11EdgeS004G011082F04LogH2_exact hBridge32
theorem q11EdgeS004G011082F04LogH0_exact : hsum (q11EdgeS004G011082F04LogY ^ 2) 0 6 = q11EdgeS004G011082F04LogH0 := by
  have hBridge1 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt2 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge6 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge8 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F04LogH0 = N3.frac (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868) (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F04LogH1 = N3.frac (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941) (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375) := rfl
  have hInt19 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108730869628697014590369 : Int) * (11697683836430379768372708627524252520627888300100168907168421909478505891858340949223182357454808941 : Int) * (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) = (423966445392209318600325804348669907278091370842805456024093574750167983193602153992327801104195753315053231778480091229743 : Int) * 3494206272568147963960225 * 34435479590531066523522239141176476273656867816416360240016636050238042799696842431996897844527734375 := rfl
  have hBridge23 : ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH1) = N3.frac (423966445392209318600325804348669907278091370842805456024093574750167983193602153992327801104195753315053231778480091229743) (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 + (423966445392209318600325804348669907278091370842805456024093574750167983193602153992327801104195753315053231778480091229743 : Int) * 1) * (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) = (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868 : Int) * 1 * 40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH1)) = N3.frac (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868) (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868 : Int) * 40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 = (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868 : Int) * 40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F04LogY ^ 2) * q11EdgeS004G011082F04LogH1)) = q11EdgeS004G011082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 0 5 q11EdgeS004G011082F04LogH1 q11EdgeS004G011082F04LogH0 q11EdgeS004G011082F04LogH1_exact hBridge32
theorem q11EdgeS004G011082F04LogP0_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F04LogP0 := by
  have hBridge1 : q11EdgeS004G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082F04LogP1_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F04LogP1 := by
  have hBridge1 : q11EdgeS004G011082F04LogP1 = N3.frac (108730869628697014590369) (3494206272568147963960225) := rfl
  have hBridge2 : q11EdgeS004G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt4 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge8 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge10 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108730869628697014590369 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1 * 3494206272568147963960225 := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogP0 * (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108730869628697014590369 : Int) * 3494206272568147963960225 = (108730869628697014590369 : Int) * 3494206272568147963960225 := rfl
  have hBridge19 : (q11EdgeS004G011082F04LogP0 * (q11EdgeS004G011082F04LogY ^ 2)) = q11EdgeS004G011082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 0 q11EdgeS004G011082F04LogP0 q11EdgeS004G011082F04LogP1 q11EdgeS004G011082F04LogP0_exact hBridge19
theorem q11EdgeS004G011082F04LogP2_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F04LogP2 := by
  have hBridge1 : q11EdgeS004G011082F04LogP2 = N3.frac (11822402010212706863492936956164651264867556161) (12209477475254590342510488416014549125465382050625) := rfl
  have hBridge2 : q11EdgeS004G011082F04LogP1 = N3.frac (108730869628697014590369) (3494206272568147963960225) := rfl
  have hBridge3 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt4 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge8 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge10 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge9.trans hBridge8
  have hInt11 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12209477475254590342510488416014549125465382050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108730869628697014590369 : Int) * (108730869628697014590369 : Int) * (12209477475254590342510488416014549125465382050625 : Int) = (11822402010212706863492936956164651264867556161 : Int) * 3494206272568147963960225 * 3494206272568147963960225 := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogP1 * (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (11822402010212706863492936956164651264867556161) (12209477475254590342510488416014549125465382050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12209477475254590342510488416014549125465382050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12209477475254590342510488416014549125465382050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11822402010212706863492936956164651264867556161 : Int) * 12209477475254590342510488416014549125465382050625 = (11822402010212706863492936956164651264867556161 : Int) * 12209477475254590342510488416014549125465382050625 := rfl
  have hBridge19 : (q11EdgeS004G011082F04LogP1 * (q11EdgeS004G011082F04LogY ^ 2)) = q11EdgeS004G011082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 1 q11EdgeS004G011082F04LogP1 q11EdgeS004G011082F04LogP2 q11EdgeS004G011082F04LogP1_exact hBridge19
theorem q11EdgeS004G011082F04LogP3_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F04LogP3 := by
  have hBridge1 : q11EdgeS004G011082F04LogP3 = N3.frac (1285460051670483341217757372908578051835425391739358575486597517213409) (42662432778814104140174900767194528108784149283434255193079353106436390625) := rfl
  have hBridge2 : q11EdgeS004G011082F04LogP2 = N3.frac (11822402010212706863492936956164651264867556161) (12209477475254590342510488416014549125465382050625) := rfl
  have hBridge3 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt4 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge8 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge10 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge9.trans hBridge8
  have hInt11 : (12209477475254590342510488416014549125465382050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42662432778814104140174900767194528108784149283434255193079353106436390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11822402010212706863492936956164651264867556161 : Int) * (108730869628697014590369 : Int) * (42662432778814104140174900767194528108784149283434255193079353106436390625 : Int) = (1285460051670483341217757372908578051835425391739358575486597517213409 : Int) * 12209477475254590342510488416014549125465382050625 * 3494206272568147963960225 := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogP2 * (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (1285460051670483341217757372908578051835425391739358575486597517213409) (42662432778814104140174900767194528108784149283434255193079353106436390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42662432778814104140174900767194528108784149283434255193079353106436390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42662432778814104140174900767194528108784149283434255193079353106436390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1285460051670483341217757372908578051835425391739358575486597517213409 : Int) * 42662432778814104140174900767194528108784149283434255193079353106436390625 = (1285460051670483341217757372908578051835425391739358575486597517213409 : Int) * 42662432778814104140174900767194528108784149283434255193079353106436390625 := rfl
  have hBridge19 : (q11EdgeS004G011082F04LogP2 * (q11EdgeS004G011082F04LogY ^ 2)) = q11EdgeS004G011082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 2 q11EdgeS004G011082F04LogP2 q11EdgeS004G011082F04LogP3 q11EdgeS004G011082F04LogP2_exact hBridge19
theorem q11EdgeS004G011082F04LogP4_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F04LogP4 := by
  have hBridge1 : q11EdgeS004G011082F04LogP4 = N3.frac (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921) (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625) := rfl
  have hBridge2 : q11EdgeS004G011082F04LogP3 = N3.frac (1285460051670483341217757372908578051835425391739358575486597517213409) (42662432778814104140174900767194528108784149283434255193079353106436390625) := rfl
  have hBridge3 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt4 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge8 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge10 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge9.trans hBridge8
  have hInt11 : (42662432778814104140174900767194528108784149283434255193079353106436390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1285460051670483341217757372908578051835425391739358575486597517213409 : Int) * (108730869628697014590369 : Int) * (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 : Int) = (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921 : Int) * 42662432778814104140174900767194528108784149283434255193079353106436390625 * 3494206272568147963960225 := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogP3 * (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921) (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921 : Int) * 149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 = (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921 : Int) * 149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 := rfl
  have hBridge19 : (q11EdgeS004G011082F04LogP3 * (q11EdgeS004G011082F04LogY ^ 2)) = q11EdgeS004G011082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 3 q11EdgeS004G011082F04LogP3 q11EdgeS004G011082F04LogP4 q11EdgeS004G011082F04LogP3_exact hBridge19
theorem q11EdgeS004G011082F04LogP5_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F04LogP5 := by
  have hBridge1 : q11EdgeS004G011082F04LogP5 = N3.frac (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849) (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625) := rfl
  have hBridge2 : q11EdgeS004G011082F04LogP4 = N3.frac (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921) (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625) := rfl
  have hBridge3 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt4 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge8 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge10 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge9.trans hBridge8
  have hInt11 : (149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139769189291081452201044631192505512925886566490019358505603101679347257965751928700489057921 : Int) * (108730869628697014590369 : Int) * (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 : Int) = (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849 : Int) * 149071340218749205729533502775655741444402025179291602770634788096268583548471179359293930062890625 * 3494206272568147963960225 := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogP4 * (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849) (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849 : Int) * 520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 = (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849 : Int) * 520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 := rfl
  have hBridge19 : (q11EdgeS004G011082F04LogP4 * (q11EdgeS004G011082F04LogY ^ 2)) = q11EdgeS004G011082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 4 q11EdgeS004G011082F04LogP4 q11EdgeS004G011082F04LogP5 q11EdgeS004G011082F04LogP4_exact hBridge19
theorem q11EdgeS004G011082F04LogP6_exact : (q11EdgeS004G011082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F04LogP6 := by
  have hBridge1 : q11EdgeS004G011082F04LogP6 = N3.frac (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281) (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625) := rfl
  have hBridge2 : q11EdgeS004G011082F04LogP5 = N3.frac (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849) (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625) := rfl
  have hBridge3 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hInt4 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge8 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge10 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge9.trans hBridge8
  have hInt11 : (520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15197225498917252286620627799512583873660371997417659492667124481505197667921783533520729169463034798584772529762849 : Int) * (108730869628697014590369 : Int) * (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 : Int) = (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281 : Int) * 520886012052493905085258664337476545281724858864628365605224822512299214775888443972180504872303006008773784480186025390625 * 3494206272568147963960225 := rfl
  have hBridge15 : (q11EdgeS004G011082F04LogP5 * (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281) (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281 : Int) * 1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 = (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281 : Int) * 1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 := rfl
  have hBridge19 : (q11EdgeS004G011082F04LogP5 * (q11EdgeS004G011082F04LogY ^ 2)) = q11EdgeS004G011082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04LogY ^ 2) 5 q11EdgeS004G011082F04LogP5 q11EdgeS004G011082F04LogP6 q11EdgeS004G011082F04LogP5_exact hBridge19
def q11EdgeS004G011082F04LogPositive : QI := ⟨((4180728971907 : Rat) / 1099511627776), ((4180728972637 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F04LogPositive_exact : logPos q11EdgeS004G011082F04LogArgument q11EdgeS004G011082F04LogK = q11EdgeS004G011082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082F04LogArgument q11EdgeS004G011082F04LogK q11EdgeS004G011082F04LogDown q11EdgeS004G011082F04LogUp q11EdgeS004G011082F04LogY q11EdgeS004G011082F04LogH0 q11EdgeS004G011082F04LogP6 q11EdgeS004G011082F04LogPositive
    q11EdgeS004G011082F04LogDown_exact q11EdgeS004G011082F04LogUp_exact q11EdgeS004G011082F04LogY_exact q11EdgeS004G011082F04LogH0_exact q11EdgeS004G011082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04LogDown = N3.frac (769767985489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082F04LogUp = N3.frac (384883992745) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082F04LogY = N3.frac (-329743642287) (1869279613265) := rfl
  have hBridge7 : q11EdgeS004G011082F04LogH0 = N3.frac (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868) (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125) := rfl
  have hBridge8 : q11EdgeS004G011082F04LogP6 = N3.frac (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281) (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (769767985489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769767985488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1869279613265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1869279613264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-329743642287 : Int) * 1 < (0 : Int) * 1869279613265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329743642286 rfl
  have hBridge16 : q11EdgeS004G011082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082F04LogY) = N3.frac (329743642287) (1869279613265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-329743642287) (1869279613265))
  have hInt18 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-329743642287 : Int) * (40532189373434240010165242958334363893970905503419189607626404908197207520937012339850226676271527215990634636752804046307868 : Int) * (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) = (-13365231753862642698629631117813452133193230660304936913388589147184401070836160260050078020296343421192800814003528800689947808865614116 : Int) * 1869279613265 * 40108222928042030691564917153985693986692814132576384151602311333447039537743410185857898875167331462675581404974323955078125 := rfl
  have hBridge22 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0) = N3.frac (-13365231753862642698629631117813452133193230660304936913388589147184401070836160260050078020296343421192800814003528800689947808865614116) (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13365231753862642698629631117813452133193230660304936913388589147184401070836160260050078020296343421192800814003528800689947808865614116 : Int) * (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) = (-26730463507725285397259262235626904266386461320609873826777178294368802141672320520100156040592686842385601628007057601379895617731228232 : Int) * 1 * 74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) = N3.frac (-26730463507725285397259262235626904266386461320609873826777178294368802141672320520100156040592686842385601628007057601379895617731228232) (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3402244365262074167357952554149282722648385782378545859440494954665092843167493424613333584237526408961753256464581299108388800718175379378231944069547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329743642287 : Int) * (1652407544440681701442405500219901184577364008307761626398493962257276844964922559953530447201530795872571607623503242022603868056449401281 : Int) * (3402244365262074167357952554149282722648385782378545859440494954665092843167493424613333584237526408961753256464581299108388800718175379378231944069547119140625 : Int) = (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * 1869279613265 * 1820083170606832123593669151837564280658225553548641889430431002066478230841260821818206748107139186305008598033511009371666636389236499277587890625 := rfl
  have hBridge32 : ((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) = N3.frac (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647) (3402244365262074167357952554149282722648385782378545859440494954665092843167493424613333584237526408961753256464581299108388800718175379378231944069547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1869279613265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-329743642287 : Int) * (-329743642287 : Int) * (3494206272568147963960225 : Int) = (108730869628697014590369 : Int) * 1869279613265 * 1869279613265 := rfl
  have hBridge37 : (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) = N3.frac (108730869628697014590369) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082F04LogY ^ 2) = (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogY) := pow_two q11EdgeS004G011082F04LogY
  have hBridge39 : (q11EdgeS004G011082F04LogY ^ 2) = N3.frac (108730869628697014590369) (3494206272568147963960225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3494206272568147963960225 - (108730869628697014590369 : Int) * 1) * (3494206272568147963960225 : Int) = (3385475402939450949369856 : Int) * 1 * 3494206272568147963960225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2)) = N3.frac (3385475402939450949369856) (3494206272568147963960225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3402244365262074167357952554149282722648385782378545859440494954665092843167493424613333584237526408961753256464581299108388800718175379378231944069547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3494206272568147963960225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3296375117808519652382909219762899273386963124277182289455871389781388082798854052843142230013373971555858568525401648956251762136387196583839950438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3385475402939450949369856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * 3494206272568147963960225 * (3296375117808519652382909219762899273386963124277182289455871389781388082798854052843142230013373971555858568525401648956251762136387196583839950438400000000000 : Int) = (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * 3402244365262074167357952554149282722648385782378545859440494954665092843167493424613333584237526408961753256464581299108388800718175379378231944069547119140625 * (3385475402939450949369856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))) = N3.frac (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647) (3296375117808519652382909219762899273386963124277182289455871389781388082798854052843142230013373971555858568525401648956251762136387196583839950438400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3296375117808519652382909219762899273386963124277182289455871389781388082798854052843142230013373971555858568525401648956251762136387196583839950438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * (1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 : Int) = (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * 1 * 3296375117808519652382909219762899273386963124277182289455871389781388082798854052843142230013373971555858568525401648956251762136387196583839950438400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2)))) = N3.frac (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647) (1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G011082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G011082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((384883992745 : Int) * 1099511627776 - (769767985489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G011082F04LogUp - q11EdgeS004G011082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (769767985489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (769767985489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (769767985489 : Int) = (1 : Int) * 1099511627776 * (769767985489 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082F04LogUp - q11EdgeS004G011082F04LogDown) / q11EdgeS004G011082F04LogDown) = N3.frac (1) (769767985489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25382088407125601323348400992174324405079616056934303628810209701316688237551176206892195171102979580980110977645592696963138568450181413695567618375680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26730463507725285397259262235626904266386461320609873826777178294368802141672320520100156040592686842385601628007057601379895617731228232 : Int) * 1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 - (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * 74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125) * (25382088407125601323348400992174324405079616056934303628810209701316688237551176206892195171102979580980110977645592696963138568450181413695567618375680000000000 : Int) = (-9049532679848466587122362420167777954983460773420604301187986538897025271883832020272985927382275904086739628644249235573883637173693971095154871117447038670023 : Int) * 74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 * 1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) = N3.frac (-9049532679848466587122362420167777954983460773420604301187986538897025271883832020272985927382275904086739628644249235573883637173693971095154871117447038670023) (25382088407125601323348400992174324405079616056934303628810209701316688237551176206892195171102979580980110977645592696963138568450181413695567618375680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25382088407125601323348400992174324405079616056934303628810209701316688237551176206892195171102979580980110977645592696963138568450181413695567618375680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9049532679848466587122362420167777954983460773420604301187986538897025271883832020272985927382275904086739628644249235573883637173693971095154871117447038670023 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 25382088407125601323348400992174324405079616056934303628810209701316688237551176206892195171102979580980110977645592696963138568450181413695567618375680000000000) * (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 : Int) = (4712480733246378724220823848376380008987532800111876371551329879024128705153190636013547388233341924370634799055835545185656219533860751219703181786638093061585570082357 : Int) * 25382088407125601323348400992174324405079616056934303628810209701316688237551176206892195171102979580980110977645592696963138568450181413695567618375680000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogK : Rat) * L2.lo)) = N3.frac (4712480733246378724220823848376380008987532800111876371551329879024128705153190636013547388233341924370634799055835545185656219533860751219703181786638093061585570082357) (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26730463507725285397259262235626904266386461320609873826777178294368802141672320520100156040592686842385601628007057601379895617731228232 : Int) * 1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 + (544870882246388202450851091197312396045765878832823045940810329206092775028841381671973255124784710953019668218996975211286276236708397299317383569647 : Int) * 74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125) * (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 : Int) = (-45247663315332217069668028923407821730531194876055076165685183619600335661680872746923356859427498231216852656456217272143884003330383315022681171492358123624477 : Int) * 74973483443676813054793728835244142508787779658096909804979243659466008526472166163022714981618267868712277590849429630003262732861328125 * 1648187558904259826191454609881449636693481562138591144727935694890694041399427026421571115006686985777929284262700824478125881068193598291919975219200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) = N3.frac (-45247663315332217069668028923407821730531194876055076165685183619600335661680872746923356859427498231216852656456217272143884003330383315022681171492358123624477) (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (769767985489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45247663315332217069668028923407821730531194876055076165685183619600335661680872746923356859427498231216852656456217272143884003330383315022681171492358123624477 : Int) * 769767985489 + (1 : Int) * 126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000) * (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 : Int) = (-45247663315167348636025640765935133130788082804758663029692361711524279295869047150791591046218174524157048649210246402954061555140371209391482457226758123624477 : Int) * 126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 * 769767985489 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogUp - q11EdgeS004G011082F04LogDown) / q11EdgeS004G011082F04LogDown)) = N3.frac (-45247663315167348636025640765935133130788082804758663029692361711524279295869047150791591046218174524157048649210246402954061555140371209391482457226758123624477) (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45247663315167348636025640765935133130788082804758663029692361711524279295869047150791591046218174524157048649210246402954061555140371209391482457226758123624477 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000) * (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 : Int) = (4712480734067423492778906211531824585978056951402009068898985733171285699024425198919922771415175325566761902074820790911679266018796946795808514359040266031668627001803 : Int) * 126910442035628006616742004960871622025398080284671518144051048506583441187755881034460975855514897904900554888227963484815692842250907068477838091878400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogUp - q11EdgeS004G011082F04LogDown) / q11EdgeS004G011082F04LogDown)) + ((q11EdgeS004G011082F04LogK : Rat) * L2.hi)) = N3.frac (4712480734067423492778906211531824585978056951402009068898985733171285699024425198919922771415175325566761902074820790911679266018796946795808514359040266031668627001803) (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4180728971907 : Int) * 1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 ≤ (4712480733246378724220823848376380008987532800111876371551329879024128705153190636013547388233341924370634799055835545185656219533860751219703181786638093061585570082357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 994455207564611824321169946387725782741420858299544101353409049548871095493138042340863512420589989086655494526342900754136271970279711425836425040521576765271448748032 rfl
  have hInt115 : (4712480733246378724220823848376380008987532800111876371551329879024128705153190636013547388233341924370634799055835545185656219533860751219703181786638093061585570082357 : Int) * 1099511627776 < ((4180728971907 : Int)+1) * 1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244904577939567927795451195808286151100357269480451193022089471023232822356040483386294454918422685765888986804008305152266978442326802914767462575478423234728551251967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogK : Rat) * L2.lo))) = N3.frac (4180728971907) 1099511627776 := root129_rdn_cert (4180728971907 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4180728972637 : Int)-1) * 1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 < (4712480734067423492778906211531824585978056951402009068898985733171285699024425198919922771415175325566761902074820790911679266018796946795808514359040266031668627001803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249441529283896045423991849297990924539858214445620472811214126469084987342659837596082463480526488977439964647260558528878182564395064241348929832052040183403016880127 rfl
  have hInt119 : (4712480734067423492778906211531824585978056951402009068898985733171285699024425198919922771415175325566761902074820790911679266018796946795808514359040266031668627001803 : Int) * 1099511627776 ≤ (4180728972637 : Int) * 1239359785504179752116621142196011933841778127779995294375498520572103917849178525727157967339012674852544481330351205906403250412606514340603887616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 989918256220283706692629292898021009301919913334374821564284394103018930506518688131075503858486185875104516683090647377525067848211450099254957783947959816596983119872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogUp - q11EdgeS004G011082F04LogDown) / q11EdgeS004G011082F04LogDown)) + ((q11EdgeS004G011082F04LogK : Rat) * L2.hi))) = N3.frac (4180728972637) 1099511627776 := root129_rup_cert (4180728972637 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082F04LogPositive.lo = N3.frac (4180728971907) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G011082F04LogPositive.hi = N3.frac (4180728972637) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4180728971907 : Int) * 1099511627776 = (4180728971907 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogK : Rat) * L2.lo))) = q11EdgeS004G011082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4180728972637 : Int) * 1099511627776 = (4180728972637 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082F04LogY * q11EdgeS004G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F04LogY) * q11EdgeS004G011082F04LogP6) / ((1 : Rat) - (q11EdgeS004G011082F04LogY ^ 2))))) + ((q11EdgeS004G011082F04LogUp - q11EdgeS004G011082F04LogDown) / q11EdgeS004G011082F04LogDown)) + ((q11EdgeS004G011082F04LogK : Rat) * L2.hi))) = q11EdgeS004G011082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082F04LogValue : QI := ⟨((4180728971907 : Rat) / 1099511627776), ((4180728972637 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F04LogValue_exact : logI q11EdgeS004G011082F04LogArgument = q11EdgeS004G011082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082F04LogArgument q11EdgeS004G011082F04LogK q11EdgeS004G011082F04LogPositive q11EdgeS004G011082F04LogValue q11EdgeS004G011082F04LogK_exact q11EdgeS004G011082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04LogArgument = N3.frac (1372451379505249522348436346853291646111582281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (1372451379505249522348436346853291646111582281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372451379505249522348436346853291646111582280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F04LogPositive.lo = N3.frac (4180728971907) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082F04LogPositive.hi = N3.frac (4180728972637) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082F04LogValue.lo = N3.frac (4180728971907) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082F04LogValue.hi = N3.frac (4180728972637) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4180728971907 : Int) * 1099511627776 = (4180728971907 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082F04LogPositive.lo = q11EdgeS004G011082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4180728972637 : Int) * 1099511627776 = (4180728972637 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082F04LogPositive.hi = q11EdgeS004G011082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082F04AtanMagnitude : Rat := ((36856973426318112842909 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082F04AtanReduced : Rat := ((3743646532050000000000 : Rat) / 36856973426318112842909)
def q11EdgeS004G011082F04AtanRatio : Rat := ((3743646532050000000000 : Rat) / 36856973426318112842909)
def q11EdgeS004G011082F04AtanDown : Rat := ((55839947093 : Rat) / 549755813888)
def q11EdgeS004G011082F04AtanUp : Rat := ((111679894187 : Rat) / 1099511627776)
def q11EdgeS004G011082F04AtanIndex : Nat := 0
theorem q11EdgeS004G011082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082F04AtanArgument = q11EdgeS004G011082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082F04AtanArgument = N3.frac (36856973426318112842909) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (36856973426318112842909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36856973426318112842909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082F04AtanMagnitude = N3.frac (36856973426318112842909) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36856973426318112842909 : Int) * 3743646532050000000000 = (36856973426318112842909 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082F04AtanArgument = q11EdgeS004G011082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082F04AtanMagnitude = q11EdgeS004G011082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G011082F04AtanMagnitude = N3.frac (36856973426318112842909) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (36856973426318112842909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33113326894268112842908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (36856973426318112842909 : Int) = (3743646532050000000000 : Int) * 1 * (36856973426318112842909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082F04AtanMagnitude) = N3.frac (3743646532050000000000) (36856973426318112842909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082F04AtanReduced = N3.frac (3743646532050000000000) (36856973426318112842909) := rfl
  have hInt14 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 36856973426318112842909 = (3743646532050000000000 : Int) * 36856973426318112842909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082F04AtanMagnitude) = q11EdgeS004G011082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082F04AtanIndex_exact : atIdx q11EdgeS004G011082F04AtanReduced = q11EdgeS004G011082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G011082F04AtanReduced = N3.frac (3743646532050000000000) (36856973426318112842909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36856973426318112842909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36856973426318112842908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3743646532050000000000 : Int) * 8 < (1 : Int) * 36856973426318112842909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6907801169918112842908 rfl
  have hBridge13 : q11EdgeS004G011082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G011082F04AtanIndex]
theorem q11EdgeS004G011082F04AtanRatio_exact : (q11EdgeS004G011082F04AtanReduced - (q11EdgeS004G011082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082F04AtanReduced * ((q11EdgeS004G011082F04AtanIndex : Rat) / 4)) = q11EdgeS004G011082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G011082F04AtanReduced = N3.frac (3743646532050000000000) (36856973426318112842909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G011082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G011082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G011082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 1 - (0 : Int) * 36856973426318112842909) * (36856973426318112842909 : Int) = (3743646532050000000000 : Int) * 36856973426318112842909 * 1 := rfl
  have hBridge16 : (q11EdgeS004G011082F04AtanReduced - ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3743646532050000000000) (36856973426318112842909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36856973426318112842909 * 1 := rfl
  have hBridge22 : (q11EdgeS004G011082F04AtanReduced * ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082F04AtanReduced * ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3743646532050000000000 : Int) * 1 * (36856973426318112842909 : Int) = (3743646532050000000000 : Int) * 36856973426318112842909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F04AtanReduced - ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F04AtanReduced * ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3743646532050000000000) (36856973426318112842909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082F04AtanRatio = N3.frac (3743646532050000000000) (36856973426318112842909) := rfl
  have hInt35 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36856973426318112842909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3743646532050000000000 : Int) * 36856973426318112842909 = (3743646532050000000000 : Int) * 36856973426318112842909 := rfl
  have hBridge38 : ((q11EdgeS004G011082F04AtanReduced - ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F04AtanReduced * ((q11EdgeS004G011082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082F04AtanDown_exact : rdn q11EdgeS004G011082F04AtanRatio = q11EdgeS004G011082F04AtanDown := by
  have hBridge1 : q11EdgeS004G011082F04AtanRatio = N3.frac (3743646532050000000000) (36856973426318112842909) := rfl
  have hInt2 : 0 < (36856973426318112842909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111679894186 : Int) * 36856973426318112842909 ≤ (3743646532050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4852144349515239572926 rfl
  have hInt4 : (3743646532050000000000 : Int) * 1099511627776 < ((111679894186 : Int)+1) * 36856973426318112842909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32004829076802873269982 rfl
  have hBridge5 : (rdn q11EdgeS004G011082F04AtanRatio) = N3.frac (111679894186) 1099511627776 := root129_rdn_cert (111679894186 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111679894186 : Int) * 549755813888 = (55839947093 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082F04AtanRatio) = q11EdgeS004G011082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082F04AtanUp_exact : rup q11EdgeS004G011082F04AtanRatio = q11EdgeS004G011082F04AtanUp := by
  have hBridge1 : q11EdgeS004G011082F04AtanRatio = N3.frac (3743646532050000000000) (36856973426318112842909) := rfl
  have hInt2 : 0 < (36856973426318112842909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111679894187 : Int)-1) * 36856973426318112842909 < (3743646532050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4852144349515239572925 rfl
  have hInt4 : (3743646532050000000000 : Int) * 1099511627776 ≤ (111679894187 : Int) * 36856973426318112842909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32004829076802873269983 rfl
  have hBridge5 : (rup q11EdgeS004G011082F04AtanRatio) = N3.frac (111679894187) 1099511627776 := root129_rup_cert (111679894187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F04AtanUp = N3.frac (111679894187) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111679894187 : Int) * 1099511627776 = (111679894187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082F04AtanRatio) = q11EdgeS004G011082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082F04AtanH0 : Rat := ((1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G011082F04AtanH1 : Rat := ((1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G011082F04AtanH2 : Rat := ((2713111015410729609866713800627613765563052390771621330769043328187415691 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G011082F04AtanH3 : Rat := ((8971090040281796844055319718338986728491448112015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G011082F04AtanH4 : Rat := ((3296483106718088878086143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G011082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F04AtanP1 : Rat := ((3118099691349039150649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G011082F04AtanP2 : Rat := ((9722545685190973216692927027603775317121201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G011082F04AtanP3 : Rat := ((30315866700120905951064648835573086965109601762042705624830809449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G011082F04AtanP4 : Rat := ((94527894600625610872853246053991966860682254166823284433806928648763660833406123682401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G011082F04AtanP5 : Rat := ((294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G011082F04AtanP6 : Rat := ((919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G011082F04AtanH6_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 6 0 = q11EdgeS004G011082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082F04AtanH5_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 5 1 = q11EdgeS004G011082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3118099691349039150649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH6)) = q11EdgeS004G011082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F04AtanDown ^ 2) 5 0 q11EdgeS004G011082F04AtanH6 q11EdgeS004G011082F04AtanH5 q11EdgeS004G011082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5aa986fa7b24695e : q11EdgeS004G011082F04AtanH4 = N3.frac (3296483106718088878086143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanH4_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 4 2 = q11EdgeS004G011082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH4 = N3.frac (3296483106718088878086143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5aa986fa7b24695e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3118099691349039150649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3118099691349039150649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH5) = N3.frac (-3118099691349039150649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3118099691349039150649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3296483106718088878086143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH5)) = N3.frac (3296483106718088878086143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3296483106718088878086143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3296483106718088878086143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH5)) = q11EdgeS004G011082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F04AtanDown ^ 2) 4 1 q11EdgeS004G011082F04AtanH5 q11EdgeS004G011082F04AtanH4 q11EdgeS004G011082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4deaf528f7b5cacd : q11EdgeS004G011082F04AtanH3 = N3.frac (8971090040281796844055319718338986728491448112015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanH3_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 3 3 = q11EdgeS004G011082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH3 = N3.frac (8971090040281796844055319718338986728491448112015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4deaf528f7b5cacd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F04AtanH4 = N3.frac (3296483106718088878086143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5aa986fa7b24695e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3118099691349039150649 : Int) * (3296483106718088878086143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10278762957594994618568597727573493661376356807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH4) = N3.frac (-10278762957594994618568597727573493661376356807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10278762957594994618568597727573493661376356807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8971090040281796844055319718338986728491448112015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH4)) = N3.frac (8971090040281796844055319718338986728491448112015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8971090040281796844055319718338986728491448112015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8971090040281796844055319718338986728491448112015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH4)) = q11EdgeS004G011082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F04AtanDown ^ 2) 3 2 q11EdgeS004G011082F04AtanH4 q11EdgeS004G011082F04AtanH3 q11EdgeS004G011082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_757451f952357811 : q11EdgeS004G011082F04AtanH2 = N3.frac (2713111015410729609866713800627613765563052390771621330769043328187415691) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanH2_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 2 4 = q11EdgeS004G011082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH2 = N3.frac (2713111015410729609866713800627613765563052390771621330769043328187415691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_757451f952357811
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F04AtanH3 = N3.frac (8971090040281796844055319718338986728491448112015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4deaf528f7b5cacd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3118099691349039150649 : Int) * (8971090040281796844055319718338986728491448112015 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3996107583666729991489904166817662721517352441570349015063252887421105 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH3) = N3.frac (-3996107583666729991489904166817662721517352441570349015063252887421105) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3996107583666729991489904166817662721517352441570349015063252887421105 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2713111015410729609866713800627613765563052390771621330769043328187415691 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH3)) = N3.frac (2713111015410729609866713800627613765563052390771621330769043328187415691) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2713111015410729609866713800627613765563052390771621330769043328187415691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2713111015410729609866713800627613765563052390771621330769043328187415691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH3)) = q11EdgeS004G011082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F04AtanDown ^ 2) 2 3 q11EdgeS004G011082F04AtanH3 q11EdgeS004G011082F04AtanH2 q11EdgeS004G011082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b8f59b8cb8d15c2 : q11EdgeS004G011082F04AtanH1 = N3.frac (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanH1_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 1 5 = q11EdgeS004G011082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH1 = N3.frac (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b8f59b8cb8d15c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F04AtanH2 = N3.frac (2713111015410729609866713800627613765563052390771621330769043328187415691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_757451f952357811
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3118099691349039150649 : Int) * (2713111015410729609866713800627613765563052390771621330769043328187415691 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-8459750619747874199045357865831671003537329132549552134770778349011070429448467214476935433459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH2) = N3.frac (-8459750619747874199045357865831671003537329132549552134770778349011070429448467214476935433459) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-8459750619747874199045357865831671003537329132549552134770778349011070429448467214476935433459 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH2)) = N3.frac (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH2)) = q11EdgeS004G011082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F04AtanDown ^ 2) 1 4 q11EdgeS004G011082F04AtanH2 q11EdgeS004G011082F04AtanH1 q11EdgeS004G011082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7909fe33e6c95e50 : q11EdgeS004G011082F04AtanH0 = N3.frac (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanH0_exact : hsum (-q11EdgeS004G011082F04AtanDown ^ 2) 0 6 = q11EdgeS004G011082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge8 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (-3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F04AtanH0 = N3.frac (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7909fe33e6c95e50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F04AtanH1 = N3.frac (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b8f59b8cb8d15c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3118099691349039150649 : Int) * (1368250643626151202344620976188762465361487070042636803495158382942653987202605012292510347162381 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4266341909578826226076260542517515243838805940408625903486758595957887464782396880191418284072130938841872591524535269 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH1) = N3.frac (-4266341909578826226076260542517515243838805940408625903486758595957887464782396880191418284072130938841872591524535269) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4266341909578826226076260542517515243838805940408625903486758595957887464782396880191418284072130938841872591524535269 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH1)) = N3.frac (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F04AtanDown ^ 2)) * q11EdgeS004G011082F04AtanH1)) = q11EdgeS004G011082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F04AtanDown ^ 2) 0 5 q11EdgeS004G011082F04AtanH1 q11EdgeS004G011082F04AtanH0 q11EdgeS004G011082F04AtanH1_exact hBridge33
theorem q11EdgeS004G011082F04AtanP0_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bafa30690d22370d : q11EdgeS004G011082F04AtanP1 = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanP1_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP1 = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bafa30690d22370d
  have hBridge2 : q11EdgeS004G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge10 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3118099691349039150649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04AtanP0 * (q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3118099691349039150649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3118099691349039150649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F04AtanP0 * (q11EdgeS004G011082F04AtanDown ^ 2)) = q11EdgeS004G011082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04AtanDown ^ 2) 0 q11EdgeS004G011082F04AtanP0 q11EdgeS004G011082F04AtanP1 q11EdgeS004G011082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d8391903c9f4406 : q11EdgeS004G011082F04AtanP2 = N3.frac (9722545685190973216692927027603775317121201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanP2_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP2 = N3.frac (9722545685190973216692927027603775317121201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d8391903c9f4406
  have hBridge2 : q11EdgeS004G011082F04AtanP1 = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bafa30690d22370d
  have hBridge3 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge10 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3118099691349039150649 : Int) * (3118099691349039150649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9722545685190973216692927027603775317121201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04AtanP1 * (q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (9722545685190973216692927027603775317121201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9722545685190973216692927027603775317121201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9722545685190973216692927027603775317121201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F04AtanP1 * (q11EdgeS004G011082F04AtanDown ^ 2)) = q11EdgeS004G011082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04AtanDown ^ 2) 1 q11EdgeS004G011082F04AtanP1 q11EdgeS004G011082F04AtanP2 q11EdgeS004G011082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c06a3bea99f9ac44 : q11EdgeS004G011082F04AtanP3 = N3.frac (30315866700120905951064648835573086965109601762042705624830809449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanP3_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP3 = N3.frac (30315866700120905951064648835573086965109601762042705624830809449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c06a3bea99f9ac44
  have hBridge2 : q11EdgeS004G011082F04AtanP2 = N3.frac (9722545685190973216692927027603775317121201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d8391903c9f4406
  have hBridge3 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge10 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9722545685190973216692927027603775317121201 : Int) * (3118099691349039150649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (30315866700120905951064648835573086965109601762042705624830809449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04AtanP2 * (q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (30315866700120905951064648835573086965109601762042705624830809449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30315866700120905951064648835573086965109601762042705624830809449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (30315866700120905951064648835573086965109601762042705624830809449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F04AtanP2 * (q11EdgeS004G011082F04AtanDown ^ 2)) = q11EdgeS004G011082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04AtanDown ^ 2) 2 q11EdgeS004G011082F04AtanP2 q11EdgeS004G011082F04AtanP3 q11EdgeS004G011082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d6a322f27ac6927 : q11EdgeS004G011082F04AtanP4 = N3.frac (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanP4_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP4 = N3.frac (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5d6a322f27ac6927
  have hBridge2 : q11EdgeS004G011082F04AtanP3 = N3.frac (30315866700120905951064648835573086965109601762042705624830809449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c06a3bea99f9ac44
  have hBridge3 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge10 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30315866700120905951064648835573086965109601762042705624830809449 : Int) * (3118099691349039150649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04AtanP3 * (q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F04AtanP3 * (q11EdgeS004G011082F04AtanDown ^ 2)) = q11EdgeS004G011082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04AtanDown ^ 2) 3 q11EdgeS004G011082F04AtanP3 q11EdgeS004G011082F04AtanP4 q11EdgeS004G011082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_33046183e7145a47 : q11EdgeS004G011082F04AtanP5 = N3.frac (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanP5_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP5 = N3.frac (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_33046183e7145a47
  have hBridge2 : q11EdgeS004G011082F04AtanP4 = N3.frac (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5d6a322f27ac6927
  have hBridge3 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge10 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94527894600625610872853246053991966860682254166823284433806928648763660833406123682401 : Int) * (3118099691349039150649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04AtanP4 * (q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F04AtanP4 * (q11EdgeS004G011082F04AtanDown ^ 2)) = q11EdgeS004G011082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04AtanDown ^ 2) 4 q11EdgeS004G011082F04AtanP4 q11EdgeS004G011082F04AtanP5 q11EdgeS004G011082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_244413b557553c79 : q11EdgeS004G011082F04AtanP6 = N3.frac (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanP6_exact : (q11EdgeS004G011082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G011082F04AtanP6 = N3.frac (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_244413b557553c79
  have hBridge2 : q11EdgeS004G011082F04AtanP5 = N3.frac (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_33046183e7145a47
  have hBridge3 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55839947093 : Int) * (55839947093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3118099691349039150649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F04AtanDown ^ 2) = (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanDown) := pow_two q11EdgeS004G011082F04AtanDown
  have hBridge10 : (q11EdgeS004G011082F04AtanDown ^ 2) = N3.frac (3118099691349039150649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294747398978085221713370503092396797718683543675676634551713234526621531613888250152830321133871689269028249 : Int) * (3118099691349039150649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F04AtanP5 * (q11EdgeS004G011082F04AtanDown ^ 2)) = N3.frac (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F04AtanP5 * (q11EdgeS004G011082F04AtanDown ^ 2)) = q11EdgeS004G011082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F04AtanDown ^ 2) 5 q11EdgeS004G011082F04AtanP5 q11EdgeS004G011082F04AtanP6 q11EdgeS004G011082F04AtanP5_exact hBridge19
def q11EdgeS004G011082F04AtanSeries : QI := ⟨((272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Rat) / (6435 * 2 ^ 507)), ((272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G011082F04AtanShifted : QI := ⟨((272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Rat) / (6435 * 2 ^ 507)), ((272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G011082F04AtanPositive : QI := ⟨((75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353 : Rat) / (122737884521484375 * 2 ^ 507)), ((75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS004G011082F04AtanValue : QI := ⟨((1615810636371 : Rat) / 1099511627776), ((1615810636373 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_abd103aab25aa223 : q11EdgeS004G011082F04AtanSeries.lo = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bea051d79173930 : q11EdgeS004G011082F04AtanSeries.hi = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanSeries_exact : atser q11EdgeS004G011082F04AtanRatio = q11EdgeS004G011082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082F04AtanRatio q11EdgeS004G011082F04AtanDown q11EdgeS004G011082F04AtanUp q11EdgeS004G011082F04AtanH0 q11EdgeS004G011082F04AtanP6 q11EdgeS004G011082F04AtanSeries
    q11EdgeS004G011082F04AtanDown_exact q11EdgeS004G011082F04AtanUp_exact q11EdgeS004G011082F04AtanH0_exact q11EdgeS004G011082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04AtanDown = N3.frac (55839947093) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082F04AtanUp = N3.frac (111679894187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082F04AtanH0 = N3.frac (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7909fe33e6c95e50
  have hBridge7 : q11EdgeS004G011082F04AtanP6 = N3.frac (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_244413b557553c79
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (55839947093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55839947093 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (55839947093 : Int) * (1243989214392198275218923729830032170101087334147936724537115176450546578256249235289412536670681996561912102141395395611 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (69464291915922985840190554066111222260932693200593198933264226367845880460761141495182504590741805052244779682491930896112044408823 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanH0) = N3.frac (69464291915922985840190554066111222260932693200593198933264226367845880460761141495182504590741805052244779682491930896112044408823) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55839947093 : Int) * (919051773779499627391439852612090692342436668707329083334588628142373883246196205084057984148700823675385488124579526692547683601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) = N3.frac (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) / (13 : Rat)) = N3.frac (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((69464291915922985840190554066111222260932693200593198933264226367845880460761141495182504590741805052244779682491930896112044408823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanH0) - ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) / (13 : Rat))) = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((69464291915922985840190554066111222260932693200593198933264226367845880460761141495182504590741805052244779682491930896112044408823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (51319802423575063841551214970950862112519403819320424714743617012389608511892555185391175452607686638719047463256500563382843929659543721893 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (272925822124848332733433491538936510546350887704117310694266666629943516206150382934819116982930332030572697677118540163350721554125206077667239566745057291 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanH0) + ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) / (13 : Rat))) = N3.frac (272925822124848332733433491538936510546350887704117310694266666629943516206150382934819116982930332030572697677118540163350721554125206077667239566745057291) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111679894187 : Int) * 549755813888 - (55839947093 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G011082F04AtanUp - q11EdgeS004G011082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((272925822124848332733433491538936510546350887704117310694266666629943516206150382934819116982930332030572697677118540163350721554125206077667239566745057291 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanH0) + ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F04AtanUp - q11EdgeS004G011082F04AtanDown)) = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082F04AtanSeries.lo = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abd103aab25aa223
  have hBridge52 : q11EdgeS004G011082F04AtanSeries.hi = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bea051d79173930
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanH0) - ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) / (13 : Rat))) = q11EdgeS004G011082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanH0) + ((q11EdgeS004G011082F04AtanDown * q11EdgeS004G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F04AtanUp - q11EdgeS004G011082F04AtanDown)) = q11EdgeS004G011082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbbaf9c2c59f8777 : q11EdgeS004G011082F04AtanShifted.lo = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7e2c3c9f8b9cfeb : q11EdgeS004G011082F04AtanShifted.hi = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanShifted_exact : atanS q11EdgeS004G011082F04AtanReduced = q11EdgeS004G011082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082F04AtanReduced q11EdgeS004G011082F04AtanRatio q11EdgeS004G011082F04AtanIndex q11EdgeS004G011082F04AtanSeries q11EdgeS004G011082F04AtanShifted
    q11EdgeS004G011082F04AtanIndex_exact q11EdgeS004G011082F04AtanRatio_exact q11EdgeS004G011082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04AtanSeries.lo = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abd103aab25aa223
  have hBridge5 : q11EdgeS004G011082F04AtanSeries.hi = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bea051d79173930
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G011082F04AtanSeries.lo) = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G011082F04AtanSeries.hi) = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G011082F04AtanShifted.lo = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbbaf9c2c59f8777
  have hBridge17 : q11EdgeS004G011082F04AtanShifted.hi = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7e2c3c9f8b9cfeb
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G011082F04AtanSeries.lo) = q11EdgeS004G011082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G011082F04AtanSeries.hi) = q11EdgeS004G011082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G011082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_627fb986440152e4 : q11EdgeS004G011082F04AtanPositive.lo = N3.frac (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca1305dfc0a2af25 : q11EdgeS004G011082F04AtanPositive.hi = N3.frac (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F04AtanPositive_exact : atanP q11EdgeS004G011082F04AtanMagnitude = q11EdgeS004G011082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082F04AtanMagnitude q11EdgeS004G011082F04AtanReduced q11EdgeS004G011082F04AtanShifted q11EdgeS004G011082F04AtanPositive
    q11EdgeS004G011082F04AtanReduced_exact q11EdgeS004G011082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04AtanMagnitude = N3.frac (36856973426318112842909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (36856973426318112842909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33113326894268112842908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082F04AtanShifted.lo = N3.frac (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbbaf9c2c59f8777
  have hBridge24 : q11EdgeS004G011082F04AtanShifted.hi = N3.frac (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7e2c3c9f8b9cfeb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (272925822127300536337105782799793514717947448394729155060483596482943842748531885271160082774614190645466932398116280190421797191128649403289336748867368971 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F04AtanShifted.hi) = N3.frac (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (272925822124797526129034152225733374843529646350625916484485539409475920025308117222392343353296794766874616067346208306362097618567457062176876618460383221 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F04AtanShifted.lo) = N3.frac (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082F04AtanPositive.lo = N3.frac (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_627fb986440152e4
  have hBridge46 : q11EdgeS004G011082F04AtanPositive.hi = N3.frac (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca1305dfc0a2af25
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F04AtanShifted.hi) = q11EdgeS004G011082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F04AtanShifted.lo) = q11EdgeS004G011082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082F04AtanValue_exact : atanI q11EdgeS004G011082F04AtanArgument = q11EdgeS004G011082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082F04AtanArgument q11EdgeS004G011082F04AtanMagnitude q11EdgeS004G011082F04AtanPositive q11EdgeS004G011082F04AtanValue
    q11EdgeS004G011082F04AtanMagnitude_exact q11EdgeS004G011082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04AtanArgument = N3.frac (36856973426318112842909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (36856973426318112842909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36856973426318112842909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F04AtanPositive.lo = N3.frac (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_627fb986440152e4
  have hBridge10 : q11EdgeS004G011082F04AtanPositive.hi = N3.frac (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca1305dfc0a2af25
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1615810636371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34277688166420692715243445830203258155540223924859505053281444045926574951409876404043398883728548178775592609918303252640440113533081014839175497378535106028751896444928 rfl
  have hInt13 : (75574811274769189878206687284385559686508292778750179586881845209286125886417647548242010480699693067781387902642489840676827609063711265286220743698543945603127335840353 : Int) * 1099511627776 < ((1615810636371 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17148748752064836907644434294517446298839882438146163697511964044157948925211414515570475735698193157322932322603300890290011658617242481982526345975064893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS004G011082F04AtanPositive.lo) = N3.frac (1615810636371) 1099511627776 := root129_rdn_cert (1615810636371 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1615810636373 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35343180169433351943688300786447580134480165683193033580963936684885350287979618578424785130733636860749589987577341178015232404270369345830513708641983887170034410192895 rfl
  have hInt17 : (75574811274816931009446631026252999157788965281106098908409079776468508102913767146995650786188859471846016043645241678690856373644860094509029972209697360381852544275871 : Int) * 1099511627776 ≤ (1615810636373 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16083256749052177679199579338273124319899940679812635169829471405199173588641672341189089488693104475348934944944262964915219367879954150991188134711616112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS004G011082F04AtanPositive.hi) = N3.frac (1615810636373) 1099511627776 := root129_rup_cert (1615810636373 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082F04AtanValue.lo = N3.frac (1615810636371) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082F04AtanValue.hi = N3.frac (1615810636373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615810636371 : Int) * 1099511627776 = (1615810636371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082F04AtanPositive.lo) = q11EdgeS004G011082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615810636373 : Int) * 1099511627776 = (1615810636373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082F04AtanPositive.hi) = q11EdgeS004G011082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082F04 : EV := ⟨⟨((7691544300345 : Rat) / 1099511627776), ((3845772151389 : Rat) / 549755813888)⟩, ⟨((4180728971907 : Rat) / 2199023255552), ((4180728972637 : Rat) / 2199023255552)⟩, ⟨((1615810636371 : Rat) / 1099511627776), ((1615810636373 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082F04AtU_exact : edge q11EdgeS004G011082F04U q11EdgeS004G011082Y = q11EdgeS004G011082F04 := by
  refine q11Edge082_exact q11EdgeS004G011082F04U q11EdgeS004G011082Y q11EdgeS004G011082F04LogArgument q11EdgeS004G011082F04AtanArgument q11EdgeS004G011082F04LogValue q11EdgeS004G011082F04AtanValue q11EdgeS004G011082F04
    q11EdgeS004G011082F04LogArgument_exact q11EdgeS004G011082F04AtanArgument_exact q11EdgeS004G011082F04LogValue_exact q11EdgeS004G011082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F04U = N3.frac (36856973426318112842909) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (36856973426318112842909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36856973426318112842909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082F04LogValue.lo = N3.frac (4180728971907) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082F04LogValue.hi = N3.frac (4180728972637) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4180728971907 : Int) * (2199023255552 : Int) = (4180728971907 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) = N3.frac (4180728971907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4180728972637 : Int) * (2199023255552 : Int) = (4180728972637 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) = N3.frac (4180728972637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082F04AtanValue.lo = N3.frac (1615810636371) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082F04AtanValue.hi = N3.frac (1615810636373) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4180728971907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1981705716355 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) - (1 : Rat)) = N3.frac (1981705716355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36856973426318112842909 : Int) * (1981705716355 : Int) * (2434099380110092073226293215232000 : Int) = (14607934985295786924293741085415339 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) - (1 : Rat))) = N3.frac (14607934985295786924293741085415339) (2434099380110092073226293215232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1615810636371 : Int) * (9508200703555047161040207872 : Int) = (9451599820780933979985234375 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.lo) = N3.frac (9451599820780933979985234375) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14607934985295786924293741085415339 : Int) * 9508200703555047161040207872 + (9451599820780933979985234375 : Int) * 2434099380110092073226293215232000) * (2434099380110092073226293215232000 : Int) = (17027544539415706023169961085415339 : Int) * 2434099380110092073226293215232000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.lo)) = N3.frac (17027544539415706023169961085415339) (2434099380110092073226293215232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4180728972637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1981705717085 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) - (1 : Rat)) = N3.frac (1981705717085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36856973426318112842909 : Int) * (1981705717085 : Int) * (2434099380110092073226293215232000 : Int) = (14607934990676905044536185560480053 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) - (1 : Rat))) = N3.frac (14607934990676905044536185560480053) (2434099380110092073226293215232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1615810636373 : Int) * (9508200703555047161040207872 : Int) = (9451599820792632875397890625 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.hi) = N3.frac (9451599820792632875397890625) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14607934990676905044536185560480053 : Int) * 9508200703555047161040207872 + (9451599820792632875397890625 : Int) * 2434099380110092073226293215232000) * (2434099380110092073226293215232000 : Int) = (17027544544799819060638045560480053 : Int) * 2434099380110092073226293215232000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.hi)) = N3.frac (17027544544799819060638045560480053) (2434099380110092073226293215232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2434099380110092073226293215232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7691544300345 : Int) * 2434099380110092073226293215232000 ≤ (17027544539415706023169961085415339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226777039031529522161220073816064 rfl
  have hInt80 : (17027544539415706023169961085415339 : Int) * 1099511627776 < ((7691544300345 : Int)+1) * 2434099380110092073226293215232000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207322341078562551065073141415935 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.lo))) = N3.frac (7691544300345) 1099511627776 := root129_rdn_cert (7691544300345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2434099380110092073226293215232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7691544302778 : Int)-1) * 2434099380110092073226293215232000 < (17027544544799819060638045560480053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2391974567804846262894293709488127 rfl
  have hInt84 : (17027544544799819060638045560480053 : Int) * 1099511627776 ≤ (7691544302778 : Int) * 2434099380110092073226293215232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42124812305245810331999505743872 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.hi))) = N3.frac (7691544302778) 1099511627776 := root129_rup_cert (7691544302778 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082F04.g.lo = N3.frac (7691544300345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7691544300345 : Int) * 1099511627776 = (7691544300345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.lo))) = q11EdgeS004G011082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082F04.g.hi = N3.frac (3845772151389) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7691544302778 : Int) * 549755813888 = (3845772151389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F04AtanValue.hi))) = q11EdgeS004G011082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082F04.l.lo = N3.frac (4180728971907) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4180728971907 : Int) * 2199023255552 = (4180728971907 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.lo) = q11EdgeS004G011082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082F04.l.hi = N3.frac (4180728972637) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4180728972637 : Int) * 2199023255552 = (4180728972637 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F04LogValue.hi) = q11EdgeS004G011082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082F04.a.lo = N3.frac (1615810636371) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615810636371 : Int) * 1099511627776 = (1615810636371 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082F04AtanValue.lo = q11EdgeS004G011082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082F04.a.hi = N3.frac (1615810636373) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615810636373 : Int) * 1099511627776 = (1615810636373 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082F04AtanValue.hi = q11EdgeS004G011082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082F04_exact : edge (q11EdgeS004G011082X + frequencyEdge 4) q11EdgeS004G011082Y = q11EdgeS004G011082F04 := by
  rw [q11EdgeS004G011082F04U_exact]
  exact q11EdgeS004G011082F04AtU_exact

end Li2Lean.P0.Q11Data
end
