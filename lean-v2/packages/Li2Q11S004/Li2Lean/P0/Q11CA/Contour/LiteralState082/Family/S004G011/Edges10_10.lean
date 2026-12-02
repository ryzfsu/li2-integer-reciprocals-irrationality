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
def q11EdgeS004G011082F01U : Rat := ((20253469752826380227909 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082F01LogArgument : Rat := ((424217926385583067081096999698214930782512281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082F01AtanArgument : Rat := ((20253469752826380227909 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082F01U_exact : q11EdgeS004G011082X + frequencyEdge 1 = q11EdgeS004G011082F01U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 2 + (3 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (20253469752826380227909 : Int) * 5534501224497244205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G011082X + frequencyEdge 1) = N3.frac (20253469752826380227909) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082F01U = N3.frac (20253469752826380227909) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20253469752826380227909 : Int) * 5534501224497244205000 = (20253469752826380227909 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X + frequencyEdge 1) = q11EdgeS004G011082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082F01LogArgument_exact : q11EdgeS004G011082F01U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082F01LogArgument := by
  have hBridge1 : q11EdgeS004G011082F01U = N3.frac (20253469752826380227909) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20253469752826380227909 : Int) * (20253469752826380227909 : Int) * (30630703803961495498646065639406082025000000 : Int) = (410203037028653075403894499698214930782512281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082F01U * q11EdgeS004G011082F01U) = N3.frac (410203037028653075403894499698214930782512281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01U ^ 2) = (q11EdgeS004G011082F01U * q11EdgeS004G011082F01U) := pow_two q11EdgeS004G011082F01U
  have hBridge8 : (q11EdgeS004G011082F01U ^ 2) = N3.frac (410203037028653075403894499698214930782512281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((410203037028653075403894499698214930782512281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (424217926385583067081096999698214930782512281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082F01U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (424217926385583067081096999698214930782512281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082F01LogArgument = N3.frac (424217926385583067081096999698214930782512281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424217926385583067081096999698214930782512281 : Int) * 30630703803961495498646065639406082025000000 = (424217926385583067081096999698214930782512281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082F01U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082F01AtanArgument_exact : q11EdgeS004G011082F01U / q11EdgeS004G011082Y = q11EdgeS004G011082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G011082F01U = N3.frac (20253469752826380227909) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20253469752826380227909 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (20253469752826380227909 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082F01U / q11EdgeS004G011082Y) = N3.frac (20253469752826380227909) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082F01AtanArgument = N3.frac (20253469752826380227909) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20253469752826380227909 : Int) * 3743646532050000000000 = (20253469752826380227909 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082F01U / q11EdgeS004G011082Y) = q11EdgeS004G011082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082F01LogK : Int := 4
def q11EdgeS004G011082F01LogDown : Rat := ((951725892745 : Rat) / 1099511627776)
def q11EdgeS004G011082F01LogUp : Rat := ((475862946373 : Rat) / 549755813888)
def q11EdgeS004G011082F01LogY : Rat := ((-147785735031 : Rat) / 2051237520521)
theorem q11EdgeS004G011082F01LogK_exact : logRed q11EdgeS004G011082F01LogArgument = q11EdgeS004G011082F01LogK := by
  have hBridge1 : q11EdgeS004G011082F01LogArgument = N3.frac (424217926385583067081096999698214930782512281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12536761116506274001435202237595735953694121 : Int) * 424217926385583067081096999698214930782512281 + (-173627052074065498299372839641854902719906680 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082F01LogArgument.num = (424217926385583067081096999698214930782512281 : Int) ∧ q11EdgeS004G011082F01LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (12536761116506274001435202237595735953694121) (-173627052074065498299372839641854902719906680) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 424217926385583067081096999698214930782512281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (424217926385583067081096999698214930782512281 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 424217926385583067081096999698214930782512281 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (424217926385583067081096999698214930782512281 : Int) * 1 * (490091260863383927978337050230497312400000000 : Int) = (424217926385583067081096999698214930782512281 : Int) * 30630703803961495498646065639406082025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082F01LogArgument / pow2z (4 : Int)) = N3.frac (424217926385583067081096999698214930782512281) (490091260863383927978337050230497312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (490091260863383927978337050230497312400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490091260863383927978337050230497312399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (424217926385583067081096999698214930782512281 : Int) * 3 ≤ (4 : Int) * 490091260863383927978337050230497312400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687711264296786510670057201827344457252463157 rfl
  have hBridge42 : (q11EdgeS004G011082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (490091260863383927978337050230497312400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490091260863383927978337050230497312399999999 rfl
  have hInt45 : (2 : Int) * 490091260863383927978337050230497312400000000 ≤ (424217926385583067081096999698214930782512281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292471257429981345286616898633650167547536843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G011082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 424217926385583067081096999698214930782512281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G011082F01LogDown_exact : rdn (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK) = q11EdgeS004G011082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogArgument = N3.frac (424217926385583067081096999698214930782512281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (490091260863383927978337050230497312400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424217926385583067081096999698214930782512281 : Int) * 1 * (490091260863383927978337050230497312400000000 : Int) = (424217926385583067081096999698214930782512281 : Int) * 30630703803961495498646065639406082025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK) = N3.frac (424217926385583067081096999698214930782512281) (490091260863383927978337050230497312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (490091260863383927978337050230497312400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (951725892745 : Int) * 490091260863383927978337050230497312400000000 ≤ (424217926385583067081096999698214930782512281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245029968331950986804116636974088979020717056 rfl
  have hInt18 : (424217926385583067081096999698214930782512281 : Int) * 1099511627776 < ((951725892745 : Int)+1) * 490091260863383927978337050230497312400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245061292531432941174220413256408333379282943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK)) = N3.frac (951725892745) 1099511627776 := root129_rdn_cert (951725892745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F01LogDown = N3.frac (951725892745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (951725892745 : Int) * 1099511627776 = (951725892745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK)) = q11EdgeS004G011082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F01LogUp_exact : rup (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK) = q11EdgeS004G011082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G011082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogArgument = N3.frac (424217926385583067081096999698214930782512281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (490091260863383927978337050230497312400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424217926385583067081096999698214930782512281 : Int) * 1 * (490091260863383927978337050230497312400000000 : Int) = (424217926385583067081096999698214930782512281 : Int) * 30630703803961495498646065639406082025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK) = N3.frac (424217926385583067081096999698214930782512281) (490091260863383927978337050230497312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (490091260863383927978337050230497312400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((951725892746 : Int)-1) * 490091260863383927978337050230497312400000000 < (424217926385583067081096999698214930782512281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245029968331950986804116636974088979020717055 rfl
  have hInt18 : (424217926385583067081096999698214930782512281 : Int) * 1099511627776 ≤ (951725892746 : Int) * 490091260863383927978337050230497312400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245061292531432941174220413256408333379282944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK)) = N3.frac (951725892746) 1099511627776 := root129_rup_cert (951725892746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082F01LogUp = N3.frac (475862946373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (951725892746 : Int) * 549755813888 = (475862946373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082F01LogArgument / pow2z q11EdgeS004G011082F01LogK)) = q11EdgeS004G011082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082F01LogY_exact : logCoordinate q11EdgeS004G011082F01LogDown = q11EdgeS004G011082F01LogY := by
  have hBridge1 : q11EdgeS004G011082F01LogDown = N3.frac (951725892745) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((951725892745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-147785735031 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082F01LogDown - (1 : Rat)) = N3.frac (-147785735031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((951725892745 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2051237520521 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082F01LogDown + (1 : Rat)) = N3.frac (2051237520521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-147785735031 : Int) * 1099511627776 * (2051237520521 : Int) = (-147785735031 : Int) * 1099511627776 * (2051237520521 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082F01LogDown - (1 : Rat)) / (q11EdgeS004G011082F01LogDown + (1 : Rat))) = N3.frac (-147785735031) (2051237520521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082F01LogDown = ((q11EdgeS004G011082F01LogDown - (1 : Rat)) / (q11EdgeS004G011082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082F01LogDown = N3.frac (-147785735031) (2051237520521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt23 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-147785735031 : Int) * 2051237520521 = (-147785735031 : Int) * 2051237520521 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082F01LogDown = q11EdgeS004G011082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082F01LogH0 : Rat := ((6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196 : Rat) / 6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005)
def q11EdgeS004G011082F01LogH1 : Rat := ((1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293 : Rat) / 4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415)
def q11EdgeS004G011082F01LogH2 : Rat := ((74766917075944858164912179060696679938989881594514771161121697476367443936 : Rat) / 372448059237874465865716939209705244185303963145883790553797074572294695605)
def q11EdgeS004G011082F01LogH3 : Rat := ((2539352675906926871278772004811656120836182279283 : Rat) / 17703690457146244855106131828861021022312691096481)
def q11EdgeS004G011082F01LogH4 : Rat := ((4225444966621128665669500 : Rat) / 37868178290338259065002969)
def q11EdgeS004G011082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F01LogP1 : Rat := ((21840623478652940570961 : Rat) / 4207575365593139896111441)
def q11EdgeS004G011082F01LogP2 : Rat := ((477012833936286074812165414633922876676463521 : Rat) / 17703690457146244855106131828861021022312691096481)
def q11EdgeS004G011082F01LogP3 : Rat := ((10418257700487625833813127701656949602241118694659515719472028413681 : Rat) / 74489611847574893173143387841941048837060792629176758110759414914458939121)
def q11EdgeS004G011082F01LogP4 : Rat := ((227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441 : Rat) / 313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361)
def q11EdgeS004G011082F01LogP5 : Rat := ((4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801 : Rat) / 1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201)
def q11EdgeS004G011082F01LogP6 : Rat := ((108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761 : Rat) / 5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641)
theorem q11EdgeS004G011082F01LogH6_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 6 0 = q11EdgeS004G011082F01LogH6 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082F01LogH5_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 5 1 = q11EdgeS004G011082F01LogH5 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21840623478652940570961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4207575365593139896111441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH6)) = q11EdgeS004G011082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 5 0 q11EdgeS004G011082F01LogH6 q11EdgeS004G011082F01LogH5 q11EdgeS004G011082F01LogH6_exact hBridge32
theorem q11EdgeS004G011082F01LogH4_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 4 2 = q11EdgeS004G011082F01LogH4 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH4 = N3.frac (4225444966621128665669500) (37868178290338259065002969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21840623478652940570961 : Int) * (1 : Int) * (4207575365593139896111441 : Int) = (1985511225332085506451 : Int) * 4207575365593139896111441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH5) = N3.frac (1985511225332085506451) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37868178290338259065002969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4207575365593139896111441 + (1985511225332085506451 : Int) * 9) * (37868178290338259065002969 : Int) = (4225444966621128665669500 : Int) * 9 * 4207575365593139896111441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH5)) = N3.frac (4225444966621128665669500) (37868178290338259065002969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37868178290338259065002969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37868178290338259065002969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4225444966621128665669500 : Int) * 37868178290338259065002969 = (4225444966621128665669500 : Int) * 37868178290338259065002969 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH5)) = q11EdgeS004G011082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 4 1 q11EdgeS004G011082F01LogH5 q11EdgeS004G011082F01LogH4 q11EdgeS004G011082F01LogH5_exact hBridge32
theorem q11EdgeS004G011082F01LogH3_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 3 3 = q11EdgeS004G011082F01LogH3 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH3 = N3.frac (2539352675906926871278772004811656120836182279283) (17703690457146244855106131828861021022312691096481) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F01LogH4 = N3.frac (4225444966621128665669500) (37868178290338259065002969) := rfl
  have hInt19 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37868178290338259065002969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21840623478652940570961 : Int) * (4225444966621128665669500 : Int) * (17703690457146244855106131828861021022312691096481 : Int) = (10254039171749034835038886402938831934369265500 : Int) * 4207575365593139896111441 * 37868178290338259065002969 := rfl
  have hBridge23 : ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH4) = N3.frac (10254039171749034835038886402938831934369265500) (17703690457146244855106131828861021022312691096481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17703690457146244855106131828861021022312691096481 + (10254039171749034835038886402938831934369265500 : Int) * 7) * (17703690457146244855106131828861021022312691096481 : Int) = (2539352675906926871278772004811656120836182279283 : Int) * 7 * 17703690457146244855106131828861021022312691096481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH4)) = N3.frac (2539352675906926871278772004811656120836182279283) (17703690457146244855106131828861021022312691096481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2539352675906926871278772004811656120836182279283 : Int) * 17703690457146244855106131828861021022312691096481 = (2539352675906926871278772004811656120836182279283 : Int) * 17703690457146244855106131828861021022312691096481 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH4)) = q11EdgeS004G011082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 3 2 q11EdgeS004G011082F01LogH4 q11EdgeS004G011082F01LogH3 q11EdgeS004G011082F01LogH4_exact hBridge32
theorem q11EdgeS004G011082F01LogH2_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 2 4 = q11EdgeS004G011082F01LogH2 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH2 = N3.frac (74766917075944858164912179060696679938989881594514771161121697476367443936) (372448059237874465865716939209705244185303963145883790553797074572294695605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F01LogH3 = N3.frac (2539352675906926871278772004811656120836182279283) (17703690457146244855106131828861021022312691096481) := rfl
  have hInt19 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21840623478652940570961 : Int) * (2539352675906926871278772004811656120836182279283 : Int) * (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) = (55461045673992998353758243751126220385817793067602610072456512381700963 : Int) * 4207575365593139896111441 * 17703690457146244855106131828861021022312691096481 := rfl
  have hBridge23 : ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH3) = N3.frac (55461045673992998353758243751126220385817793067602610072456512381700963) (74489611847574893173143387841941048837060792629176758110759414914458939121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372448059237874465865716939209705244185303963145883790553797074572294695605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74489611847574893173143387841941048837060792629176758110759414914458939121 + (55461045673992998353758243751126220385817793067602610072456512381700963 : Int) * 5) * (372448059237874465865716939209705244185303963145883790553797074572294695605 : Int) = (74766917075944858164912179060696679938989881594514771161121697476367443936 : Int) * 5 * 74489611847574893173143387841941048837060792629176758110759414914458939121 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH3)) = N3.frac (74766917075944858164912179060696679938989881594514771161121697476367443936) (372448059237874465865716939209705244185303963145883790553797074572294695605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372448059237874465865716939209705244185303963145883790553797074572294695605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372448059237874465865716939209705244185303963145883790553797074572294695605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74766917075944858164912179060696679938989881594514771161121697476367443936 : Int) * 372448059237874465865716939209705244185303963145883790553797074572294695605 = (74766917075944858164912179060696679938989881594514771161121697476367443936 : Int) * 372448059237874465865716939209705244185303963145883790553797074572294695605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH3)) = q11EdgeS004G011082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 2 3 q11EdgeS004G011082F01LogH3 q11EdgeS004G011082F01LogH2 q11EdgeS004G011082F01LogH3_exact hBridge32
theorem q11EdgeS004G011082F01LogH1_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 1 5 = q11EdgeS004G011082F01LogH1 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH1 = N3.frac (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293) (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F01LogH2 = N3.frac (74766917075944858164912179060696679938989881594514771161121697476367443936) (372448059237874465865716939209705244185303963145883790553797074572294695605) := rfl
  have hInt19 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372448059237874465865716939209705244185303963145883790553797074572294695605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1567103279012255080702384675596133217984218702518683097832968081493560487467792590844912450252916805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21840623478652940570961 : Int) * (74766917075944858164912179060696679938989881594514771161121697476367443936 : Int) * (1567103279012255080702384675596133217984218702518683097832968081493560487467792590844912450252916805 : Int) = (1632956084515378731794522110089941815804467974431400514973316126485255204258875201055803997142496 : Int) * 4207575365593139896111441 * 372448059237874465865716939209705244185303963145883790553797074572294695605 := rfl
  have hBridge23 : ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH2) = N3.frac (1632956084515378731794522110089941815804467974431400514973316126485255204258875201055803997142496) (1567103279012255080702384675596133217984218702518683097832968081493560487467792590844912450252916805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1567103279012255080702384675596133217984218702518683097832968081493560487467792590844912450252916805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1567103279012255080702384675596133217984218702518683097832968081493560487467792590844912450252916805 + (1632956084515378731794522110089941815804467974431400514973316126485255204258875201055803997142496 : Int) * 3) * (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 : Int) = (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293 : Int) * 3 * 1567103279012255080702384675596133217984218702518683097832968081493560487467792590844912450252916805 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH2)) = N3.frac (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293) (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293 : Int) * 4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 = (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293 : Int) * 4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH2)) = q11EdgeS004G011082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 1 4 q11EdgeS004G011082F01LogH2 q11EdgeS004G011082F01LogH1 q11EdgeS004G011082F01LogH2_exact hBridge32
theorem q11EdgeS004G011082F01LogH0_exact : hsum (q11EdgeS004G011082F01LogY ^ 2) 0 6 = q11EdgeS004G011082F01LogH0 := by
  have hBridge1 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt2 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge6 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge8 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082F01LogH0 = N3.frac (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196) (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082F01LogH1 = N3.frac (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293) (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415) := rfl
  have hInt19 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21840623478652940570961 : Int) * (1572002147265801216897768241926403043431632106441977299377888029873016253080569216448079862244344293 : Int) * (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) = (11444502335355431847948672547336979885171212217844834132628019961124454392010228170324552182225107132025686481188160625191 : Int) * 4207575365593139896111441 * 4701309837036765242107154026788399653952656107556049293498904244480681462403377772534737350758750415 := rfl
  have hBridge23 : ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH1) = N3.frac (11444502335355431847948672547336979885171212217844834132628019961124454392010228170324552182225107132025686481188160625191) (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 + (11444502335355431847948672547336979885171212217844834132628019961124454392010228170324552182225107132025686481188160625191 : Int) * 1) * (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) = (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196 : Int) * 1 * 6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH1)) = N3.frac (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196) (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196 : Int) * 6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 = (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196 : Int) * 6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082F01LogY ^ 2) * q11EdgeS004G011082F01LogH1)) = q11EdgeS004G011082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 0 5 q11EdgeS004G011082F01LogH1 q11EdgeS004G011082F01LogH0 q11EdgeS004G011082F01LogH1_exact hBridge32
theorem q11EdgeS004G011082F01LogP0_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F01LogP0 := by
  have hBridge1 : q11EdgeS004G011082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082F01LogP1_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F01LogP1 := by
  have hBridge1 : q11EdgeS004G011082F01LogP1 = N3.frac (21840623478652940570961) (4207575365593139896111441) := rfl
  have hBridge2 : q11EdgeS004G011082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt4 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge8 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge10 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21840623478652940570961 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 1 * 4207575365593139896111441 := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogP0 * (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21840623478652940570961 : Int) * 4207575365593139896111441 = (21840623478652940570961 : Int) * 4207575365593139896111441 := rfl
  have hBridge19 : (q11EdgeS004G011082F01LogP0 * (q11EdgeS004G011082F01LogY ^ 2)) = q11EdgeS004G011082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 0 q11EdgeS004G011082F01LogP0 q11EdgeS004G011082F01LogP1 q11EdgeS004G011082F01LogP0_exact hBridge19
theorem q11EdgeS004G011082F01LogP2_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F01LogP2 := by
  have hBridge1 : q11EdgeS004G011082F01LogP2 = N3.frac (477012833936286074812165414633922876676463521) (17703690457146244855106131828861021022312691096481) := rfl
  have hBridge2 : q11EdgeS004G011082F01LogP1 = N3.frac (21840623478652940570961) (4207575365593139896111441) := rfl
  have hBridge3 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt4 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge8 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge10 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge9.trans hBridge8
  have hInt11 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21840623478652940570961 : Int) * (21840623478652940570961 : Int) * (17703690457146244855106131828861021022312691096481 : Int) = (477012833936286074812165414633922876676463521 : Int) * 4207575365593139896111441 * 4207575365593139896111441 := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogP1 * (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (477012833936286074812165414633922876676463521) (17703690457146244855106131828861021022312691096481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (477012833936286074812165414633922876676463521 : Int) * 17703690457146244855106131828861021022312691096481 = (477012833936286074812165414633922876676463521 : Int) * 17703690457146244855106131828861021022312691096481 := rfl
  have hBridge19 : (q11EdgeS004G011082F01LogP1 * (q11EdgeS004G011082F01LogY ^ 2)) = q11EdgeS004G011082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 1 q11EdgeS004G011082F01LogP1 q11EdgeS004G011082F01LogP2 q11EdgeS004G011082F01LogP1_exact hBridge19
theorem q11EdgeS004G011082F01LogP3_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F01LogP3 := by
  have hBridge1 : q11EdgeS004G011082F01LogP3 = N3.frac (10418257700487625833813127701656949602241118694659515719472028413681) (74489611847574893173143387841941048837060792629176758110759414914458939121) := rfl
  have hBridge2 : q11EdgeS004G011082F01LogP2 = N3.frac (477012833936286074812165414633922876676463521) (17703690457146244855106131828861021022312691096481) := rfl
  have hBridge3 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt4 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge8 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge10 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge9.trans hBridge8
  have hInt11 : (17703690457146244855106131828861021022312691096481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (477012833936286074812165414633922876676463521 : Int) * (21840623478652940570961 : Int) * (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) = (10418257700487625833813127701656949602241118694659515719472028413681 : Int) * 17703690457146244855106131828861021022312691096481 * 4207575365593139896111441 := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogP2 * (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (10418257700487625833813127701656949602241118694659515719472028413681) (74489611847574893173143387841941048837060792629176758110759414914458939121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10418257700487625833813127701656949602241118694659515719472028413681 : Int) * 74489611847574893173143387841941048837060792629176758110759414914458939121 = (10418257700487625833813127701656949602241118694659515719472028413681 : Int) * 74489611847574893173143387841941048837060792629176758110759414914458939121 := rfl
  have hBridge19 : (q11EdgeS004G011082F01LogP2 * (q11EdgeS004G011082F01LogY ^ 2)) = q11EdgeS004G011082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 2 q11EdgeS004G011082F01LogP2 q11EdgeS004G011082F01LogP3 q11EdgeS004G011082F01LogP2_exact hBridge19
theorem q11EdgeS004G011082F01LogP4_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F01LogP4 := by
  have hBridge1 : q11EdgeS004G011082F01LogP4 = N3.frac (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441) (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361) := rfl
  have hBridge2 : q11EdgeS004G011082F01LogP3 = N3.frac (10418257700487625833813127701656949602241118694659515719472028413681) (74489611847574893173143387841941048837060792629176758110759414914458939121) := rfl
  have hBridge3 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt4 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge8 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge10 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge9.trans hBridge8
  have hInt11 : (74489611847574893173143387841941048837060792629176758110759414914458939121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10418257700487625833813127701656949602241118694659515719472028413681 : Int) * (21840623478652940570961 : Int) * (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 : Int) = (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441 : Int) * 74489611847574893173143387841941048837060792629176758110759414914458939121 * 4207575365593139896111441 := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogP3 * (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441) (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441 : Int) * 313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 = (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441 : Int) * 313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 := rfl
  have hBridge19 : (q11EdgeS004G011082F01LogP3 * (q11EdgeS004G011082F01LogY ^ 2)) = q11EdgeS004G011082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 3 q11EdgeS004G011082F01LogP3 q11EdgeS004G011082F01LogP4 q11EdgeS004G011082F01LogP3_exact hBridge19
theorem q11EdgeS004G011082F01LogP5_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F01LogP5 := by
  have hBridge1 : q11EdgeS004G011082F01LogP5 = N3.frac (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801) (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201) := rfl
  have hBridge2 : q11EdgeS004G011082F01LogP4 = N3.frac (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441) (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361) := rfl
  have hBridge3 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt4 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge8 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge10 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge9.trans hBridge8
  have hInt11 : (313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227541243739926835965833548485466230285867232718606250124493200751488165940415687243717441 : Int) * (21840623478652940570961 : Int) * (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 : Int) = (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801 : Int) * 313420655802451016140476935119226643596843740503736619566593616298712097493558518168982490050583361 * 4207575365593139896111441 := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogP4 * (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801) (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801 : Int) * 1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 = (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801 : Int) * 1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 := rfl
  have hBridge19 : (q11EdgeS004G011082F01LogP4 * (q11EdgeS004G011082F01LogY ^ 2)) = q11EdgeS004G011082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 4 q11EdgeS004G011082F01LogP4 q11EdgeS004G011082F01LogP5 q11EdgeS004G011082F01LogP4_exact hBridge19
theorem q11EdgeS004G011082F01LogP6_exact : (q11EdgeS004G011082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F01LogP6 := by
  have hBridge1 : q11EdgeS004G011082F01LogP6 = N3.frac (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761) (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641) := rfl
  have hBridge2 : q11EdgeS004G011082F01LogP5 = N3.frac (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801) (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201) := rfl
  have hBridge3 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hInt4 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge8 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge10 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge9.trans hBridge8
  have hInt11 : (1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4969642630388137489202362900159622637994055531718019895086874448388749448306841885234209982237273868286693830801 : Int) * (21840623478652940570961 : Int) * (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 : Int) = (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761 : Int) * 1318741030422439497353733635120299117826442443408057589496489466331321317908177824868931567246636193020195392156597516333201 * 4207575365593139896111441 := rfl
  have hBridge15 : (q11EdgeS004G011082F01LogP5 * (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761) (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761 : Int) * 5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 = (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761 : Int) * 5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 := rfl
  have hBridge19 : (q11EdgeS004G011082F01LogP5 * (q11EdgeS004G011082F01LogY ^ 2)) = q11EdgeS004G011082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01LogY ^ 2) 5 q11EdgeS004G011082F01LogP5 q11EdgeS004G011082F01LogP6 q11EdgeS004G011082F01LogP5_exact hBridge19
def q11EdgeS004G011082F01LogPositive : QI := ⟨((361223160125 : Rat) / 137438953472), ((2889785281003 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F01LogPositive_exact : logPos q11EdgeS004G011082F01LogArgument q11EdgeS004G011082F01LogK = q11EdgeS004G011082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082F01LogArgument q11EdgeS004G011082F01LogK q11EdgeS004G011082F01LogDown q11EdgeS004G011082F01LogUp q11EdgeS004G011082F01LogY q11EdgeS004G011082F01LogH0 q11EdgeS004G011082F01LogP6 q11EdgeS004G011082F01LogPositive
    q11EdgeS004G011082F01LogDown_exact q11EdgeS004G011082F01LogUp_exact q11EdgeS004G011082F01LogY_exact q11EdgeS004G011082F01LogH0_exact q11EdgeS004G011082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F01LogDown = N3.frac (951725892745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082F01LogUp = N3.frac (475862946373) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082F01LogY = N3.frac (-147785735031) (2051237520521) := rfl
  have hBridge7 : q11EdgeS004G011082F01LogH0 = N3.frac (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196) (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005) := rfl
  have hBridge8 : q11EdgeS004G011082F01LogP6 = N3.frac (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761) (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (951725892745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951725892744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2051237520521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2051237520520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-147785735031 : Int) * 1 < (0 : Int) * 2051237520521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147785735030 rfl
  have hBridge16 : q11EdgeS004G011082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082F01LogY) = N3.frac (147785735031) (2051237520521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-147785735031) (2051237520521))
  have hInt18 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-147785735031 : Int) * (6605149654447552918616616848148832569017383429258132781615075351617731043932899352514982388415406072233002647264175742291196 : Int) * (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) = (-976146896672287266317026044594173732896786047509272544165580514149277157260090483854370650711990725749294975722105033308864432900087076 : Int) * 2051237520521 * 6593705152112197486768668175601495589132212217040287947482447331656606589540889124344657836233180965100976960782987581666005 := rfl
  have hBridge22 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0) = N3.frac (-976146896672287266317026044594173732896786047509272544165580514149277157260090483854370650711990725749294975722105033308864432900087076) (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-976146896672287266317026044594173732896786047509272544165580514149277157260090483854370650711990725749294975722105033308864432900087076 : Int) * (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) = (-1952293793344574532634052089188347465793572095018545088331161028298554314520180967708741301423981451498589951444210066617728865800174152 : Int) * 1 * 13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) = N3.frac (-1952293793344574532634052089188347465793572095018545088331161028298554314520180967708741301423981451498589951444210066617728865800174152) (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11381706292992865555729757032356509669744209155052785639840560249043586939632607670617655514013094253640614599050806844650580470908075337762542029727170885945961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147785735031 : Int) * (108540093513769713195922855031543583939493811913766498626909391282668001592777830217946311162100941315430016183725319126600201267969761 : Int) * (11381706292992865555729757032356509669744209155052785639840560249043586939632607670617655514013094253640614599050806844650580470908075337762542029727170885945961 : Int) = (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * 2051237520521 * 5548702273202369890051212752602062303169325166742058826989449569049460305385716058621869127799056853278164480187980936733568720442421526304784252641 := rfl
  have hBridge32 : ((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) = N3.frac (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591) (11381706292992865555729757032356509669744209155052785639840560249043586939632607670617655514013094253640614599050806844650580470908075337762542029727170885945961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2051237520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-147785735031 : Int) * (-147785735031 : Int) * (4207575365593139896111441 : Int) = (21840623478652940570961 : Int) * 2051237520521 * 2051237520521 := rfl
  have hBridge37 : (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) = N3.frac (21840623478652940570961) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082F01LogY ^ 2) = (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogY) := pow_two q11EdgeS004G011082F01LogY
  have hBridge39 : (q11EdgeS004G011082F01LogY ^ 2) = N3.frac (21840623478652940570961) (4207575365593139896111441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4207575365593139896111441 - (21840623478652940570961 : Int) * 1) * (4207575365593139896111441 : Int) = (4185734742114486955540480 : Int) * 1 * 4207575365593139896111441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2)) = N3.frac (4185734742114486955540480) (4207575365593139896111441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11381706292992865555729757032356509669744209155052785639840560249043586939632607670617655514013094253640614599050806844650580470908075337762542029727170885945961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4207575365593139896111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11322626290832326905983037543062690050426816223209154663769829639454339996445171759928496627823039542840447726448501341583004729326644627217953185504910460846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4185734742114486955540480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * 4207575365593139896111441 * (11322626290832326905983037543062690050426816223209154663769829639454339996445171759928496627823039542840447726448501341583004729326644627217953185504910460846080 : Int) = (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * 11381706292992865555729757032356509669744209155052785639840560249043586939632607670617655514013094253640614599050806844650580470908075337762542029727170885945961 * (4185734742114486955540480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))) = N3.frac (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591) (11322626290832326905983037543062690050426816223209154663769829639454339996445171759928496627823039542840447726448501341583004729326644627217953185504910460846080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11322626290832326905983037543062690050426816223209154663769829639454339996445171759928496627823039542840447726448501341583004729326644627217953185504910460846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) = (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * 1 * 11322626290832326905983037543062690050426816223209154663769829639454339996445171759928496627823039542840447726448501341583004729326644627217953185504910460846080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2)))) = N3.frac (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591) (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G011082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G011082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((475862946373 : Int) * 1099511627776 - (951725892745 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G011082F01LogUp - q11EdgeS004G011082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (951725892745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (951725892745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (951725892745 : Int) = (1 : Int) * 1099511627776 * (951725892745 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082F01LogUp - q11EdgeS004G011082F01LogDown) / q11EdgeS004G011082F01LogDown) = N3.frac (1) (951725892745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1952293793344574532634052089188347465793572095018545088331161028298554314520180967708741301423981451498589951444210066617728865800174152 : Int) * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 - (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * 13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605) * (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) = (-817178395761702657795036261471788822073285820165847017796119077942244066031317822235705036891824616659644908399833557403800102729829145788028905301312994964887 : Int) * 13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) = N3.frac (-817178395761702657795036261471788822073285820165847017796119077942244066031317822235705036891824616659644908399833557403800102729829145788028905301312994964887) (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-817178395761702657795036261471788822073285820165847017796119077942244066031317822235705036891824616659644908399833557403800102729829145788028905301312994964887 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040) * (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 : Int) = (1419002016476342659121688039762287900206475828843567569636705682679877535136253333901449642554857173133952340176104368341750463661794212546471291180428787414643316922328630297 : Int) * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogK : Rat) * L2.lo)) = N3.frac (1419002016476342659121688039762287900206475828843567569636705682679877535136253333901449642554857173133952340176104368341750463661794212546471291180428787414643316922328630297) (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1132262629083232690598303754306269005042681622320915466376982963945433999644517175992849662782303954284044772644850134158300472932664462721795318550491046084608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1952293793344574532634052089188347465793572095018545088331161028298554314520180967708741301423981451498589951444210066617728865800174152 : Int) * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 + (16040677500265932584325519243208725243010139623752046787281056626545874506132550379840518522386127402517820963552071826929653688459449326466397591 : Int) * 13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605) * (1132262629083232690598303754306269005042681622320915466376982963945433999644517175992849662782303954284044772644850134158300472932664462721795318550491046084608 : Int) = (-163435679152334115288007145921324034206959880543072199503374314769733900783612946097338554358212987124520027229005704352374599717235057296130397280532012433941 : Int) * 13525255407265167118760050612830212440030877142133304554557775528756270252138603379166510799027082997242421813431241701775310094555588605 * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) = N3.frac (-163435679152334115288007145921324034206959880543072199503374314769733900783612946097338554358212987124520027229005704352374599717235057296130397280532012433941) (1132262629083232690598303754306269005042681622320915466376982963945433999644517175992849662782303954284044772644850134158300472932664462721795318550491046084608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1132262629083232690598303754306269005042681622320915466376982963945433999644517175992849662782303954284044772644850134158300472932664462721795318550491046084608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (951725892745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-163435679152334115288007145921324034206959880543072199503374314769733900783612946097338554358212987124520027229005704352374599717235057296130397280532012433941 : Int) * 951725892745 + (1 : Int) * 1132262629083232690598303754306269005042681622320915466376982963945433999644517175992849662782303954284044772644850134158300472932664462721795318550491046084608) * (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) = (-817178395755722106204464421720535156972370165423260903712772349607083994169480560166014579092427085856686315975665694510926520848826541060223194521699523332713 : Int) * 1132262629083232690598303754306269005042681622320915466376982963945433999644517175992849662782303954284044772644850134158300472932664462721795318550491046084608 * 951725892745 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogUp - q11EdgeS004G011082F01LogDown) / q11EdgeS004G011082F01LogDown)) = N3.frac (-817178395755722106204464421720535156972370165423260903712772349607083994169480560166014579092427085856686315975665694510926520848826541060223194521699523332713) (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-817178395755722106204464421720535156972370165423260903712772349607083994169480560166014579092427085856686315975665694510926520848826541060223194521699523332713 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040) * (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 : Int) = (1419002016476913008968834750380585316789811870277732713048742612838643173601121585830599188013869001968754546757202347122359067838687409359193661350856754570730229685066841063 : Int) * 5661313145416163452991518771531345025213408111604577331884914819727169998222585879964248313911519771420223863224250670791502364663322313608976592752455230423040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogUp - q11EdgeS004G011082F01LogDown) / q11EdgeS004G011082F01LogDown)) + ((q11EdgeS004G011082F01LogK : Rat) * L2.hi)) = N3.frac (1419002016476913008968834750380585316789811870277732713048742612838643173601121585830599188013869001968754546757202347122359067838687409359193661350856754570730229685066841063) (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2889785281000 : Int) * 539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 ≤ (1419002016476342659121688039762287900206475828843567569636705682679877535136253333901449642554857173133952340176104368341750463661794212546471291180428787414643316922328630297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487008110050178211875632221923951850481842871914026992512694183882535101443133302272410370269753037797560408370169275434684796068573777896514249657712047709398858262980329472 rfl
  have hInt115 : (1419002016476342659121688039762287900206475828843567569636705682679877535136253333901449642554857173133952340176104368341750463661794212546471291180428787414643316922328630297 : Int) * 1099511627776 < ((2889785281000 : Int)+1) * 539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52896784341469456294487900177960173559657993221602406966686883367446778575347559387998442626166740208060916476503800316763107055598653439791043687973456290601141737019670527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogK : Rat) * L2.lo))) = N3.frac (2889785281000) 1099511627776 := root129_rdn_cert (2889785281000 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2889785281003 : Int)-1) * 539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 < (1419002016476913008968834750380585316789811870277732713048742612838643173601121585830599188013869001968754546757202347122359067838687409359193661350856754570730229685066841063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34304610104955456543607894959515076085939514211975944244365312785780809409040529920197755069981038765976161087297086418900463876937167279984369310127957998198256541408165887 rfl
  have hInt119 : (1419002016476913008968834750380585316789811870277732713048742612838643173601121585830599188013869001968754546757202347122359067838687409359193661350856754570730229685066841063 : Int) * 1099511627776 ≤ (2889785281003 : Int) * 539904894391647668170120122101912024041500865135629399479381067249981880018480861660408812895919778005621324846673075751447903124172431336305293345685504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505600284286692211626512227142396947955561350923653455235015754464201070609440331740211057825938739239645163759375989332547439247235264056320924035557546001801743458591834112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogUp - q11EdgeS004G011082F01LogDown) / q11EdgeS004G011082F01LogDown)) + ((q11EdgeS004G011082F01LogK : Rat) * L2.hi))) = N3.frac (2889785281003) 1099511627776 := root129_rup_cert (2889785281003 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082F01LogPositive.lo = N3.frac (361223160125) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G011082F01LogPositive.hi = N3.frac (2889785281003) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2889785281000 : Int) * 137438953472 = (361223160125 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogK : Rat) * L2.lo))) = q11EdgeS004G011082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2889785281003 : Int) * 1099511627776 = (2889785281003 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082F01LogY * q11EdgeS004G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082F01LogY) * q11EdgeS004G011082F01LogP6) / ((1 : Rat) - (q11EdgeS004G011082F01LogY ^ 2))))) + ((q11EdgeS004G011082F01LogUp - q11EdgeS004G011082F01LogDown) / q11EdgeS004G011082F01LogDown)) + ((q11EdgeS004G011082F01LogK : Rat) * L2.hi))) = q11EdgeS004G011082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082F01LogValue : QI := ⟨((361223160125 : Rat) / 137438953472), ((2889785281003 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082F01LogValue_exact : logI q11EdgeS004G011082F01LogArgument = q11EdgeS004G011082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082F01LogArgument q11EdgeS004G011082F01LogK q11EdgeS004G011082F01LogPositive q11EdgeS004G011082F01LogValue q11EdgeS004G011082F01LogK_exact q11EdgeS004G011082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F01LogArgument = N3.frac (424217926385583067081096999698214930782512281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (424217926385583067081096999698214930782512281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424217926385583067081096999698214930782512280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F01LogPositive.lo = N3.frac (361223160125) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G011082F01LogPositive.hi = N3.frac (2889785281003) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082F01LogValue.lo = N3.frac (361223160125) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G011082F01LogValue.hi = N3.frac (2889785281003) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (361223160125 : Int) * 137438953472 = (361223160125 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G011082F01LogPositive.lo = q11EdgeS004G011082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2889785281003 : Int) * 1099511627776 = (2889785281003 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082F01LogPositive.hi = q11EdgeS004G011082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082F01AtanMagnitude : Rat := ((20253469752826380227909 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082F01AtanReduced : Rat := ((3743646532050000000000 : Rat) / 20253469752826380227909)
def q11EdgeS004G011082F01AtanRatio : Rat := ((-5278883624626380227909 : Rat) / 84757525543355520911636)
def q11EdgeS004G011082F01AtanDown : Rat := ((-17119995805 : Rat) / 274877906944)
def q11EdgeS004G011082F01AtanUp : Rat := ((-68479983219 : Rat) / 1099511627776)
def q11EdgeS004G011082F01AtanIndex : Nat := 1
theorem q11EdgeS004G011082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082F01AtanArgument = q11EdgeS004G011082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082F01AtanArgument = N3.frac (20253469752826380227909) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (20253469752826380227909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20253469752826380227909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082F01AtanMagnitude = N3.frac (20253469752826380227909) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20253469752826380227909 : Int) * 3743646532050000000000 = (20253469752826380227909 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082F01AtanArgument = q11EdgeS004G011082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082F01AtanMagnitude = q11EdgeS004G011082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G011082F01AtanMagnitude = N3.frac (20253469752826380227909) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (20253469752826380227909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16509823220776380227908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (20253469752826380227909 : Int) = (3743646532050000000000 : Int) * 1 * (20253469752826380227909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082F01AtanMagnitude) = N3.frac (3743646532050000000000) (20253469752826380227909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082F01AtanReduced = N3.frac (3743646532050000000000) (20253469752826380227909) := rfl
  have hInt14 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 20253469752826380227909 = (3743646532050000000000 : Int) * 20253469752826380227909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082F01AtanMagnitude) = q11EdgeS004G011082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082F01AtanIndex_exact : atIdx q11EdgeS004G011082F01AtanReduced = q11EdgeS004G011082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G011082F01AtanReduced = N3.frac (3743646532050000000000) (20253469752826380227909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20253469752826380227909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20253469752826380227908 rfl
  have hInt12 : (1 : Int) * 20253469752826380227909 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9695702503573619772091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20253469752826380227909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20253469752826380227908 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3743646532050000000000 : Int) * 8 < (3 : Int) * 20253469752826380227909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30811237002079140683726 rfl
  have hBridge25 : q11EdgeS004G011082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G011082F01AtanIndex]
theorem q11EdgeS004G011082F01AtanRatio_exact : (q11EdgeS004G011082F01AtanReduced - (q11EdgeS004G011082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082F01AtanReduced * ((q11EdgeS004G011082F01AtanIndex : Rat) / 4)) = q11EdgeS004G011082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G011082F01AtanReduced = N3.frac (3743646532050000000000) (20253469752826380227909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G011082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G011082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81013879011305520911636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 4 - (1 : Int) * 20253469752826380227909) * (81013879011305520911636 : Int) = (-5278883624626380227909 : Int) * 20253469752826380227909 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082F01AtanReduced - ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5278883624626380227909) (81013879011305520911636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (1 : Int) * (20253469752826380227909 : Int) = (935911633012500000000 : Int) * 20253469752826380227909 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082F01AtanReduced * ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (935911633012500000000) (20253469752826380227909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20253469752826380227909 + (935911633012500000000 : Int) * 1) * (20253469752826380227909 : Int) = (21189381385838880227909 : Int) * 1 * 20253469752826380227909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082F01AtanReduced * ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21189381385838880227909) (20253469752826380227909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81013879011305520911636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20253469752826380227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84757525543355520911636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21189381385838880227909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5278883624626380227909 : Int) * 20253469752826380227909 * (84757525543355520911636 : Int) = (-5278883624626380227909 : Int) * 81013879011305520911636 * (21189381385838880227909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082F01AtanReduced - ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F01AtanReduced * ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5278883624626380227909) (84757525543355520911636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082F01AtanRatio = N3.frac (-5278883624626380227909) (84757525543355520911636) := rfl
  have hInt35 : (84757525543355520911636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (84757525543355520911636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5278883624626380227909 : Int) * 84757525543355520911636 = (-5278883624626380227909 : Int) * 84757525543355520911636 := rfl
  have hBridge38 : ((q11EdgeS004G011082F01AtanReduced - ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082F01AtanReduced * ((q11EdgeS004G011082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082F01AtanDown_exact : rdn q11EdgeS004G011082F01AtanRatio = q11EdgeS004G011082F01AtanDown := by
  have hBridge1 : q11EdgeS004G011082F01AtanRatio = N3.frac (-5278883624626380227909) (84757525543355520911636) := rfl
  have hInt2 : 0 < (84757525543355520911636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-68479983220 : Int) * 84757525543355520911636 ≤ (-5278883624626380227909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24685170304265927947536 rfl
  have hInt4 : (-5278883624626380227909 : Int) * 1099511627776 < ((-68479983220 : Int)+1) * 84757525543355520911636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60072355239089592964099 rfl
  have hBridge5 : (rdn q11EdgeS004G011082F01AtanRatio) = N3.frac (-68479983220) 1099511627776 := root129_rdn_cert (-68479983220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68479983220 : Int) * 274877906944 = (-17119995805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082F01AtanRatio) = q11EdgeS004G011082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082F01AtanUp_exact : rup q11EdgeS004G011082F01AtanRatio = q11EdgeS004G011082F01AtanUp := by
  have hBridge1 : q11EdgeS004G011082F01AtanRatio = N3.frac (-5278883624626380227909) (84757525543355520911636) := rfl
  have hInt2 : 0 < (84757525543355520911636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-68479983219 : Int)-1) * 84757525543355520911636 < (-5278883624626380227909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24685170304265927947535 rfl
  have hInt4 : (-5278883624626380227909 : Int) * 1099511627776 ≤ (-68479983219 : Int) * 84757525543355520911636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60072355239089592964100 rfl
  have hBridge5 : (rup q11EdgeS004G011082F01AtanRatio) = N3.frac (-68479983219) 1099511627776 := root129_rup_cert (-68479983219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082F01AtanUp = N3.frac (-68479983219) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68479983219 : Int) * 1099511627776 = (-68479983219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082F01AtanRatio) = q11EdgeS004G011082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082F01AtanH0 : Rat := ((154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563 : Rat) / (63 * 2 ^ 380))
def q11EdgeS004G011082F01AtanH1 : Rat := ((682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021 : Rat) / (63 * 2 ^ 304))
def q11EdgeS004G011082F01AtanH2 : Rat := ((27100555437213481332293879572819471161370874858045168618248619443126103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS004G011082F01AtanH3 : Rat := ((51226389903275313078583688390605226207137391789 : Rat) / (63 * 2 ^ 152))
def q11EdgeS004G011082F01AtanH4 : Rat := ((75318059334344418111661 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G011082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082F01AtanP1 : Rat := ((293094256363217598025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G011082F01AtanP2 : Rat := ((85904243113107519450415912315050483900625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G011082F01AtanP3 : Rat := ((25178040253681305105023742318886994939605316128998945296265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G011082F01AtanP4 : Rat := ((7379538984835880684784820921383792575562062957847518762289460896017972314875390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G011082F01AtanP5 : Rat := ((2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G011082F01AtanP6 : Rat := ((633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G011082F01AtanH6_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 6 0 = q11EdgeS004G011082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082F01AtanH5_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 5 1 = q11EdgeS004G011082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-293094256363217598025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH6)) = q11EdgeS004G011082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F01AtanDown ^ 2) 5 0 q11EdgeS004G011082F01AtanH6 q11EdgeS004G011082F01AtanH5 q11EdgeS004G011082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ac8fea5b67ba923 : q11EdgeS004G011082F01AtanH4 = N3.frac (75318059334344418111661) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanH4_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 4 2 = q11EdgeS004G011082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH4 = N3.frac (75318059334344418111661) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1ac8fea5b67ba923
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-293094256363217598025 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-26644932396656145275 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH5) = N3.frac (-26644932396656145275) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-26644932396656145275 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75318059334344418111661 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH5)) = N3.frac (75318059334344418111661) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75318059334344418111661 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75318059334344418111661 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH5)) = q11EdgeS004G011082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F01AtanDown ^ 2) 4 1 q11EdgeS004G011082F01AtanH5 q11EdgeS004G011082F01AtanH4 q11EdgeS004G011082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e93e223568f5f6c : q11EdgeS004G011082F01AtanH3 = N3.frac (51226389903275313078583688390605226207137391789) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanH3_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 3 3 = q11EdgeS004G011082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH3 = N3.frac (51226389903275313078583688390605226207137391789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e93e223568f5f6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F01AtanH4 = N3.frac (75318059334344418111661) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1ac8fea5b67ba923
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-293094256363217598025 : Int) * (75318059334344418111661 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-22075290591320377073515215653799814663069525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH4) = N3.frac (-22075290591320377073515215653799814663069525) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-22075290591320377073515215653799814663069525 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51226389903275313078583688390605226207137391789 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH4)) = N3.frac (51226389903275313078583688390605226207137391789) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51226389903275313078583688390605226207137391789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51226389903275313078583688390605226207137391789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH4)) = q11EdgeS004G011082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F01AtanDown ^ 2) 3 2 q11EdgeS004G011082F01AtanH4 q11EdgeS004G011082F01AtanH3 q11EdgeS004G011082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_18946dece7af3a68 : q11EdgeS004G011082F01AtanH2 = N3.frac (27100555437213481332293879572819471161370874858045168618248619443126103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanH2_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 2 4 = q11EdgeS004G011082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH2 = N3.frac (27100555437213481332293879572819471161370874858045168618248619443126103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_18946dece7af3a68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F01AtanH3 = N3.frac (51226389903275313078583688390605226207137391789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e93e223568f5f6c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-293094256363217598025 : Int) * (51226389903275313078583688390605226207137391789 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-15014160654872716146094326979263311531073343975145688540763937616725 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH3) = N3.frac (-15014160654872716146094326979263311531073343975145688540763937616725) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-15014160654872716146094326979263311531073343975145688540763937616725 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27100555437213481332293879572819471161370874858045168618248619443126103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH3)) = N3.frac (27100555437213481332293879572819471161370874858045168618248619443126103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27100555437213481332293879572819471161370874858045168618248619443126103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27100555437213481332293879572819471161370874858045168618248619443126103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH3)) = q11EdgeS004G011082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F01AtanDown ^ 2) 2 3 q11EdgeS004G011082F01AtanH3 q11EdgeS004G011082F01AtanH2 q11EdgeS004G011082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f71dddf69eee1965 : q11EdgeS004G011082F01AtanH1 = N3.frac (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021) (((63 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanH1_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 1 5 = q11EdgeS004G011082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH1 = N3.frac (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f71dddf69eee1965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F01AtanH2 = N3.frac (27100555437213481332293879572819471161370874858045168618248619443126103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_18946dece7af3a68
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-293094256363217598025 : Int) * (27100555437213481332293879572819471161370874858045168618248619443126103 : Int) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (-1588603428580047735061319559082616104840710779754348128538431226237310241873788845767749315 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH2) = N3.frac (-1588603428580047735061319559082616104840710779754348128538431226237310241873788845767749315) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 304 : Nat) : Int) + (-1588603428580047735061319559082616104840710779754348128538431226237310241873788845767749315 : Int) * 3) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021 : Int) * 3 * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH2)) = N3.frac (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021 : Int) * ((63 * 2 ^ 304 : Nat) : Int) = (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021 : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH2)) = q11EdgeS004G011082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F01AtanDown ^ 2) 1 4 q11EdgeS004G011082F01AtanH2 q11EdgeS004G011082F01AtanH1 q11EdgeS004G011082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52fcacc64dca5fb2 : q11EdgeS004G011082F01AtanH0 = N3.frac (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563) (((63 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanH0_exact : hsum (-q11EdgeS004G011082F01AtanDown ^ 2) 0 6 = q11EdgeS004G011082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge8 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (-293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082F01AtanH0 = N3.frac (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_52fcacc64dca5fb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082F01AtanH1 = N3.frac (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f71dddf69eee1965
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-293094256363217598025 : Int) * (682855484619807277251136431746468446008452669492000232085204759756834806478607344431853769021 : Int) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (-200141020468186985711111287198798949250845229611616283434623938919318848498926121018265391323667627657850775783525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH1) = N3.frac (-200141020468186985711111287198798949250845229611616283434623938919318848498926121018265391323667627657850775783525) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 380 : Nat) : Int) + (-200141020468186985711111287198798949250845229611616283434623938919318848498926121018265391323667627657850775783525 : Int) * 1) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563 : Int) * 1 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH1)) = N3.frac (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563 : Int) * ((63 * 2 ^ 380 : Nat) : Int) = (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563 : Int) * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082F01AtanDown ^ 2)) * q11EdgeS004G011082F01AtanH1)) = q11EdgeS004G011082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082F01AtanDown ^ 2) 0 5 q11EdgeS004G011082F01AtanH1 q11EdgeS004G011082F01AtanH0 q11EdgeS004G011082F01AtanH1_exact hBridge33
theorem q11EdgeS004G011082F01AtanP0_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3849d5a4b3db10d : q11EdgeS004G011082F01AtanP1 = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanP1_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP1 = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3849d5a4b3db10d
  have hBridge2 : q11EdgeS004G011082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge10 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (293094256363217598025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01AtanP0 * (q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293094256363217598025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (293094256363217598025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F01AtanP0 * (q11EdgeS004G011082F01AtanDown ^ 2)) = q11EdgeS004G011082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01AtanDown ^ 2) 0 q11EdgeS004G011082F01AtanP0 q11EdgeS004G011082F01AtanP1 q11EdgeS004G011082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b24682dd6dc57bc0 : q11EdgeS004G011082F01AtanP2 = N3.frac (85904243113107519450415912315050483900625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanP2_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP2 = N3.frac (85904243113107519450415912315050483900625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b24682dd6dc57bc0
  have hBridge2 : q11EdgeS004G011082F01AtanP1 = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3849d5a4b3db10d
  have hBridge3 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge10 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293094256363217598025 : Int) * (293094256363217598025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (85904243113107519450415912315050483900625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01AtanP1 * (q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (85904243113107519450415912315050483900625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85904243113107519450415912315050483900625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (85904243113107519450415912315050483900625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F01AtanP1 * (q11EdgeS004G011082F01AtanDown ^ 2)) = q11EdgeS004G011082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01AtanDown ^ 2) 1 q11EdgeS004G011082F01AtanP1 q11EdgeS004G011082F01AtanP2 q11EdgeS004G011082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3853a8005611dc81 : q11EdgeS004G011082F01AtanP3 = N3.frac (25178040253681305105023742318886994939605316128998945296265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanP3_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP3 = N3.frac (25178040253681305105023742318886994939605316128998945296265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3853a8005611dc81
  have hBridge2 : q11EdgeS004G011082F01AtanP2 = N3.frac (85904243113107519450415912315050483900625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b24682dd6dc57bc0
  have hBridge3 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge10 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85904243113107519450415912315050483900625 : Int) * (293094256363217598025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (25178040253681305105023742318886994939605316128998945296265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01AtanP2 * (q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (25178040253681305105023742318886994939605316128998945296265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25178040253681305105023742318886994939605316128998945296265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (25178040253681305105023742318886994939605316128998945296265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F01AtanP2 * (q11EdgeS004G011082F01AtanDown ^ 2)) = q11EdgeS004G011082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01AtanDown ^ 2) 2 q11EdgeS004G011082F01AtanP2 q11EdgeS004G011082F01AtanP3 q11EdgeS004G011082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6df1faeb880995f0 : q11EdgeS004G011082F01AtanP4 = N3.frac (7379538984835880684784820921383792575562062957847518762289460896017972314875390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanP4_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP4 = N3.frac (7379538984835880684784820921383792575562062957847518762289460896017972314875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6df1faeb880995f0
  have hBridge2 : q11EdgeS004G011082F01AtanP3 = N3.frac (25178040253681305105023742318886994939605316128998945296265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3853a8005611dc81
  have hBridge3 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge10 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25178040253681305105023742318886994939605316128998945296265625 : Int) * (293094256363217598025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7379538984835880684784820921383792575562062957847518762289460896017972314875390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01AtanP3 * (q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (7379538984835880684784820921383792575562062957847518762289460896017972314875390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7379538984835880684784820921383792575562062957847518762289460896017972314875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7379538984835880684784820921383792575562062957847518762289460896017972314875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F01AtanP3 * (q11EdgeS004G011082F01AtanDown ^ 2)) = q11EdgeS004G011082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01AtanDown ^ 2) 3 q11EdgeS004G011082F01AtanP3 q11EdgeS004G011082F01AtanP4 q11EdgeS004G011082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfbcba9960578c2a : q11EdgeS004G011082F01AtanP5 = N3.frac (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanP5_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP5 = N3.frac (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cfbcba9960578c2a
  have hBridge2 : q11EdgeS004G011082F01AtanP4 = N3.frac (7379538984835880684784820921383792575562062957847518762289460896017972314875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6df1faeb880995f0
  have hBridge3 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge10 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7379538984835880684784820921383792575562062957847518762289460896017972314875390625 : Int) * (293094256363217598025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01AtanP4 * (q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F01AtanP4 * (q11EdgeS004G011082F01AtanDown ^ 2)) = q11EdgeS004G011082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01AtanDown ^ 2) 4 q11EdgeS004G011082F01AtanP4 q11EdgeS004G011082F01AtanP5 q11EdgeS004G011082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be301fc282d6c6dd : q11EdgeS004G011082F01AtanP6 = N3.frac (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanP6_exact : (q11EdgeS004G011082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G011082F01AtanP6 = N3.frac (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_be301fc282d6c6dd
  have hBridge2 : q11EdgeS004G011082F01AtanP5 = N3.frac (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cfbcba9960578c2a
  have hBridge3 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17119995805 : Int) * (-17119995805 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293094256363217598025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082F01AtanDown ^ 2) = (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanDown) := pow_two q11EdgeS004G011082F01AtanDown
  have hBridge10 : (q11EdgeS004G011082F01AtanDown ^ 2) = N3.frac (293094256363217598025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2162900491063846156015713089209251994437475122915958694942472987004379894680812539383738359996103515625 : Int) * (293094256363217598025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082F01AtanP5 * (q11EdgeS004G011082F01AtanDown ^ 2)) = N3.frac (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082F01AtanP5 * (q11EdgeS004G011082F01AtanDown ^ 2)) = q11EdgeS004G011082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082F01AtanDown ^ 2) 5 q11EdgeS004G011082F01AtanP5 q11EdgeS004G011082F01AtanP6 q11EdgeS004G011082F01AtanP5_exact hBridge19
def q11EdgeS004G011082F01AtanSeries : QI := ⟨((-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995 : Rat) / (819 * 2 ^ 494)), ((-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS004G011082F01AtanShifted : QI := ⟨((3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881 : Rat) / (390529632568359375 * 2 ^ 494)), ((3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS004G011082F01AtanPositive : QI := ⟨((27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313 : Rat) / (390529632568359375 * 2 ^ 494)), ((27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS004G011082F01AtanValue : QI := ⟨((1526143580029 : Rat) / 1099511627776), ((1526143580031 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_63059a4104c12afd : q11EdgeS004G011082F01AtanSeries.lo = N3.frac (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d0e59e9bf202f02 : q11EdgeS004G011082F01AtanSeries.hi = N3.frac (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanSeries_exact : atser q11EdgeS004G011082F01AtanRatio = q11EdgeS004G011082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082F01AtanRatio q11EdgeS004G011082F01AtanDown q11EdgeS004G011082F01AtanUp q11EdgeS004G011082F01AtanH0 q11EdgeS004G011082F01AtanP6 q11EdgeS004G011082F01AtanSeries
    q11EdgeS004G011082F01AtanDown_exact q11EdgeS004G011082F01AtanUp_exact q11EdgeS004G011082F01AtanH0_exact q11EdgeS004G011082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F01AtanDown = N3.frac (-17119995805) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G011082F01AtanUp = N3.frac (-68479983219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082F01AtanH0 = N3.frac (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_52fcacc64dca5fb2
  have hBridge7 : q11EdgeS004G011082F01AtanP6 = N3.frac (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_be301fc282d6c6dd
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17119995805 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17119995804 rfl
  have hBridge11 : q11EdgeS004G011082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-17119995805 : Int) * (154945258377835074912637609107116680408250628147846079971611781340298210626771340661425407987285687708018246936049563 : Int) * (((63 * 2 ^ 418 : Nat) : Int) : Int) = (-2652662173433177587486216609399067364234776441279739808899688215634482643379331772817828910062744466897812452408622621832083215 : Int) * 274877906944 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanH0) = N3.frac (-2652662173433177587486216609399067364234776441279739808899688215634482643379331772817828910062744466897812452408622621832083215) (((63 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082F01AtanDown) = N3.frac (17119995805) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17119995805) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17119995805 : Int) * (633933711015996158727188529897404054046304965696081839412121234043265147866009014206714697731980283673931217304570556640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) = N3.frac (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) / (13 : Rat)) = N3.frac (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-2652662173433177587486216609399067364234776441279739808899688215634482643379331772817828910062744466897812452408622621832083215 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanH0) - (((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) / (13 : Rat))) = N3.frac (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-2652662173433177587486216609399067364234776441279739808899688215634482643379331772817828910062744466897812452408622621832083215 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10852942473241936525305581771287674485662734288467589995672199192972122519968779025311141028003345470840412428112791337014014892578125 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (-2605583331144971919328665871732829881773168800673060508931999386072241758610506780481521024185891394865845041769775520917313501472557906084867947807245 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanH0) + (((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) / (13 : Rat))) = N3.frac (-2605583331144971919328665871732829881773168800673060508931999386072241758610506780481521024185891394865845041769775520917313501472557906084867947807245) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-68479983219 : Int) * 274877906944 - (-17119995805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G011082F01AtanUp - q11EdgeS004G011082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-2605583331144971919328665871732829881773168800673060508931999386072241758610506780481521024185891394865845041769775520917313501472557906084867947807245 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 494 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349 : Int) * ((819 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanH0) + (((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F01AtanUp - q11EdgeS004G011082F01AtanDown)) = N3.frac (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082F01AtanSeries.lo = N3.frac (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63059a4104c12afd
  have hBridge53 : q11EdgeS004G011082F01AtanSeries.hi = N3.frac (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d0e59e9bf202f02
  have hInt54 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanH0) - (((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) / (13 : Rat))) = q11EdgeS004G011082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082F01AtanDown * q11EdgeS004G011082F01AtanH0) + (((-q11EdgeS004G011082F01AtanDown) * q11EdgeS004G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G011082F01AtanUp - q11EdgeS004G011082F01AtanDown)) = q11EdgeS004G011082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_93ecbcf6081434ef : q11EdgeS004G011082F01AtanShifted.lo = N3.frac (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc9ab8567ab46c52 : q11EdgeS004G011082F01AtanShifted.hi = N3.frac (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanShifted_exact : atanS q11EdgeS004G011082F01AtanReduced = q11EdgeS004G011082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082F01AtanReduced q11EdgeS004G011082F01AtanRatio q11EdgeS004G011082F01AtanIndex q11EdgeS004G011082F01AtanSeries q11EdgeS004G011082F01AtanShifted
    q11EdgeS004G011082F01AtanIndex_exact q11EdgeS004G011082F01AtanRatio_exact q11EdgeS004G011082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082F01AtanSeries.lo = N3.frac (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63059a4104c12afd
  have hBridge9 : q11EdgeS004G011082F01AtanSeries.hi = N3.frac (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d0e59e9bf202f02
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (-2605583331144973286799417500216832070276471982920045702436519732988581213307605094968958540252048584069614570191304846809279443684266369850744412650995 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881 : Int) * 1000000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G011082F01AtanSeries.lo) = N3.frac (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (-2605583331106873940755987340957796525058911155000380043370212922624527168330254391555769158636825764751632410717342592584799453489993756405902481998349 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727 : Int) * 1000000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G011082F01AtanSeries.hi) = N3.frac (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082F01AtanShifted.lo = N3.frac (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93ecbcf6081434ef
  have hBridge21 : q11EdgeS004G011082F01AtanShifted.hi = N3.frac (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc9ab8567ab46c52
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G011082F01AtanSeries.lo) = q11EdgeS004G011082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G011082F01AtanSeries.hi) = q11EdgeS004G011082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_25d0683eea09d258 : q11EdgeS004G011082F01AtanPositive.lo = N3.frac (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10256f4f9884aabe : q11EdgeS004G011082F01AtanPositive.hi = N3.frac (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082F01AtanPositive_exact : atanP q11EdgeS004G011082F01AtanMagnitude = q11EdgeS004G011082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082F01AtanMagnitude q11EdgeS004G011082F01AtanReduced q11EdgeS004G011082F01AtanShifted q11EdgeS004G011082F01AtanPositive
    q11EdgeS004G011082F01AtanReduced_exact q11EdgeS004G011082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F01AtanMagnitude = N3.frac (20253469752826380227909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (20253469752826380227909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16509823220776380227908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082F01AtanShifted.lo = N3.frac (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93ecbcf6081434ef
  have hBridge24 : q11EdgeS004G011082F01AtanShifted.hi = N3.frac (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc9ab8567ab46c52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3650841542079882659778144930548375400343486300720020546035104359636225115551168290279896927969635721590611056719168692109860322625378202306001616396586087447703843727 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F01AtanShifted.hi) = N3.frac (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3650841542061715475841449593190912790955511131670353652615671007771425265834414954391320512923442141579707768164296005844601296924731633048153790005190874187788192881 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F01AtanShifted.lo) = N3.frac (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082F01AtanPositive.lo = N3.frac (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25d0683eea09d258
  have hBridge46 : q11EdgeS004G011082F01AtanPositive.hi = N3.frac (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_10256f4f9884aabe
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082F01AtanShifted.hi) = q11EdgeS004G011082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082F01AtanShifted.lo) = q11EdgeS004G011082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082F01AtanValue_exact : atanI q11EdgeS004G011082F01AtanArgument = q11EdgeS004G011082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082F01AtanArgument q11EdgeS004G011082F01AtanMagnitude q11EdgeS004G011082F01AtanPositive q11EdgeS004G011082F01AtanValue
    q11EdgeS004G011082F01AtanMagnitude_exact q11EdgeS004G011082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F01AtanArgument = N3.frac (20253469752826380227909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (20253469752826380227909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20253469752826380227909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082F01AtanPositive.lo = N3.frac (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25d0683eea09d258
  have hBridge10 : q11EdgeS004G011082F01AtanPositive.hi = N3.frac (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_10256f4f9884aabe
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1526143580029 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6783734426241461307124398246149281981759791708667498704728096022893570932905676672735346821310721758964359024860189062730973227740117988622711742410695045743418277888 rfl
  have hInt13 : (27724735932726232276602036365574509427142238730845416117765620610943758251860355296514303269840688155482098235451308620165404720074809653391629910651512606941115059313 : Int) * 1099511627776 < ((1526143580029 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13190578563671020235856290278855430552678504219790402643347291085959393552198917412253174260009590150253596104736936125951619679145328149391754305589304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS004G011082F01AtanPositive.lo) = N3.frac (1526143580029) 1099511627776 := root129_rdn_cert (1526143580029 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1526143580031 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6784451528480816826466755995884871425095396538443870847714258516104207552609063464852056870586930978812840940001134258989429337713100008944491113416503265247178522623 rfl
  have hInt17 : (27724735932744399460638603267881534444245117342520106573857245442450847608317485567947144507312404705917944129412782865976753521423441848592890701577335050891103040399 : Int) * 1099511627776 ≤ (1526143580031 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13189861461431664716513932529119841109342899390014030500361128592748756932495530620136464210733380930405114189595990929693163569172346129069974934583496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS004G011082F01AtanPositive.hi) = N3.frac (1526143580031) 1099511627776 := root129_rup_cert (1526143580031 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082F01AtanValue.lo = N3.frac (1526143580029) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082F01AtanValue.hi = N3.frac (1526143580031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1526143580029 : Int) * 1099511627776 = (1526143580029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082F01AtanPositive.lo) = q11EdgeS004G011082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1526143580031 : Int) * 1099511627776 = (1526143580031 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082F01AtanPositive.hi) = q11EdgeS004G011082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082F01 : EV := ⟨⟨((2296233300833 : Rat) / 1099511627776), ((287029162605 : Rat) / 137438953472)⟩, ⟨((361223160125 : Rat) / 274877906944), ((2889785281003 : Rat) / 2199023255552)⟩, ⟨((1526143580029 : Rat) / 1099511627776), ((1526143580031 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082F01AtU_exact : edge q11EdgeS004G011082F01U q11EdgeS004G011082Y = q11EdgeS004G011082F01 := by
  refine q11Edge082_exact q11EdgeS004G011082F01U q11EdgeS004G011082Y q11EdgeS004G011082F01LogArgument q11EdgeS004G011082F01AtanArgument q11EdgeS004G011082F01LogValue q11EdgeS004G011082F01AtanValue q11EdgeS004G011082F01
    q11EdgeS004G011082F01LogArgument_exact q11EdgeS004G011082F01AtanArgument_exact q11EdgeS004G011082F01LogValue_exact q11EdgeS004G011082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082F01U = N3.frac (20253469752826380227909) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (20253469752826380227909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20253469752826380227909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082F01LogValue.lo = N3.frac (361223160125) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G011082F01LogValue.hi = N3.frac (2889785281003) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (361223160125 : Int) * (274877906944 : Int) = (361223160125 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) = N3.frac (361223160125) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2889785281003 : Int) * (2199023255552 : Int) = (2889785281003 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) = N3.frac (2889785281003) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082F01AtanValue.lo = N3.frac (1526143580029) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082F01AtanValue.hi = N3.frac (1526143580031) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((361223160125 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (86345253181 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) - (1 : Rat)) = N3.frac (86345253181) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1521312112568807545766433259520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20253469752826380227909 : Int) * (86345253181 : Int) * (1521312112568807545766433259520000 : Int) = (1748790973601519291114575087228529 : Int) * 5534501224497244205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) - (1 : Rat))) = N3.frac (1748790973601519291114575087228529) (1521312112568807545766433259520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1526143580029 : Int) * (9508200703555047161040207872 : Int) = (8927097063728027325671015625 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.lo) = N3.frac (8927097063728027325671015625) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1521312112568807545766433259520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1521312112568807545766433259520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1748790973601519291114575087228529 : Int) * 9508200703555047161040207872 + (8927097063728027325671015625 : Int) * 1521312112568807545766433259520000) * (1521312112568807545766433259520000 : Int) = (3177126503798003663221937587228529 : Int) * 1521312112568807545766433259520000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.lo)) = N3.frac (3177126503798003663221937587228529) (1521312112568807545766433259520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2889785281003 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (690762025451 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) - (1 : Rat)) = N3.frac (690762025451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20253469752826380227909 : Int) * (690762025451 : Int) * (12170496900550460366131466076160000 : Int) = (13990327788872914738175079838511959 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) - (1 : Rat))) = N3.frac (13990327788872914738175079838511959) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1526143580031 : Int) * (9508200703555047161040207872 : Int) = (8927097063739726221083671875 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.hi) = N3.frac (8927097063739726221083671875) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((13990327788872914738175079838511959 : Int) * 9508200703555047161040207872 + (8927097063739726221083671875 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (25417012030459764301162179838511959 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.hi)) = N3.frac (25417012030459764301162179838511959) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1521312112568807545766433259520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2296233300833 : Int) * 1521312112568807545766433259520000 ≤ (3177126503798003663221937587228529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117436398388742925512988115861504 rfl
  have hInt80 : (3177126503798003663221937587228529 : Int) * 1099511627776 < ((2296233300833 : Int)+1) * 1521312112568807545766433259520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403875714180064620253445143658495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.lo))) = N3.frac (2296233300833) 1099511627776 := root129_rdn_cert (2296233300833 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2296233300840 : Int)-1) * 12170496900550460366131466076160000 < (25417012030459764301162179838511959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11188017841022613727504687834333183 rfl
  have hInt84 : (25417012030459764301162179838511959 : Int) * 1099511627776 ≤ (2296233300840 : Int) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982479059527846638626778241826816 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.hi))) = N3.frac (2296233300840) 1099511627776 := root129_rup_cert (2296233300840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082F01.g.lo = N3.frac (2296233300833) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2296233300833 : Int) * 1099511627776 = (2296233300833 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.lo))) = q11EdgeS004G011082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082F01.g.hi = N3.frac (287029162605) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2296233300840 : Int) * 137438953472 = (287029162605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082F01AtanValue.hi))) = q11EdgeS004G011082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082F01.l.lo = N3.frac (361223160125) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (361223160125 : Int) * 274877906944 = (361223160125 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.lo) = q11EdgeS004G011082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082F01.l.hi = N3.frac (2889785281003) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2889785281003 : Int) * 2199023255552 = (2889785281003 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082F01LogValue.hi) = q11EdgeS004G011082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082F01.a.lo = N3.frac (1526143580029) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1526143580029 : Int) * 1099511627776 = (1526143580029 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082F01AtanValue.lo = q11EdgeS004G011082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082F01.a.hi = N3.frac (1526143580031) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1526143580031 : Int) * 1099511627776 = (1526143580031 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082F01AtanValue.hi = q11EdgeS004G011082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082F01_exact : edge (q11EdgeS004G011082X + frequencyEdge 1) q11EdgeS004G011082Y = q11EdgeS004G011082F01 := by
  rw [q11EdgeS004G011082F01U_exact]
  exact q11EdgeS004G011082F01AtU_exact

end Li2Lean.P0.Q11Data
end
