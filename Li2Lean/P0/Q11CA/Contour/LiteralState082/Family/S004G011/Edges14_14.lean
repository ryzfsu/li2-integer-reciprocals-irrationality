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
def q11EdgeS004G011082E0U : Rat := ((11951717916080513920409 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082E0LogArgument : Rat := ((156858450502489934063288269186667626786727281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082E0AtanArgument : Rat := ((11951717916080513920409 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082E0U_exact : q11EdgeS004G011082X = q11EdgeS004G011082E0U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082E0U = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11951717916080513920409 : Int) * 5534501224497244205000 = (11951717916080513920409 : Int) * 5534501224497244205000 := rfl
  have hBridge6 : q11EdgeS004G011082X = q11EdgeS004G011082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G011082E0LogArgument_exact : q11EdgeS004G011082E0U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082E0LogArgument := by
  have hBridge1 : q11EdgeS004G011082E0U = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11951717916080513920409 : Int) * (11951717916080513920409 : Int) * (30630703803961495498646065639406082025000000 : Int) = (142843561145559942386085769186667626786727281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082E0U * q11EdgeS004G011082E0U) = N3.frac (142843561145559942386085769186667626786727281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0U ^ 2) = (q11EdgeS004G011082E0U * q11EdgeS004G011082E0U) := pow_two q11EdgeS004G011082E0U
  have hBridge8 : (q11EdgeS004G011082E0U ^ 2) = N3.frac (142843561145559942386085769186667626786727281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((142843561145559942386085769186667626786727281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (156858450502489934063288269186667626786727281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082E0U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (156858450502489934063288269186667626786727281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082E0LogArgument = N3.frac (156858450502489934063288269186667626786727281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156858450502489934063288269186667626786727281 : Int) * 30630703803961495498646065639406082025000000 = (156858450502489934063288269186667626786727281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082E0U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082E0AtanArgument_exact : q11EdgeS004G011082E0U / q11EdgeS004G011082Y = q11EdgeS004G011082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G011082E0U = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11951717916080513920409 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (11951717916080513920409 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082E0U / q11EdgeS004G011082Y) = N3.frac (11951717916080513920409) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082E0AtanArgument = N3.frac (11951717916080513920409) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11951717916080513920409 : Int) * 3743646532050000000000 = (11951717916080513920409 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082E0U / q11EdgeS004G011082Y) = q11EdgeS004G011082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082E0LogK : Int := 2
def q11EdgeS004G011082E0LogDown : Rat := ((1407637344429 : Rat) / 1099511627776)
def q11EdgeS004G011082E0LogUp : Rat := ((703818672215 : Rat) / 549755813888)
def q11EdgeS004G011082E0LogY : Rat := ((308125716653 : Rat) / 2507148972205)
theorem q11EdgeS004G011082E0LogK_exact : logRed q11EdgeS004G011082E0LogArgument = q11EdgeS004G011082E0LogK := by
  have hBridge1 : q11EdgeS004G011082E0LogArgument = N3.frac (156858450502489934063288269186667626786727281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10735142187860054591749947110359947571879121 : Int) * 156858450502489934063288269186667626786727281 + (-54974178206569902935368046646244490969504197 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082E0LogArgument.num = (156858450502489934063288269186667626786727281 : Int) ∧ q11EdgeS004G011082E0LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (10735142187860054591749947110359947571879121) (-54974178206569902935368046646244490969504197) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 156858450502489934063288269186667626786727281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (156858450502489934063288269186667626786727281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 156858450502489934063288269186667626786727281 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (156858450502489934063288269186667626786727281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (156858450502489934063288269186667626786727281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082E0LogArgument / pow2z (2 : Int)) = N3.frac (156858450502489934063288269186667626786727281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (156858450502489934063288269186667626786727281 : Int) * 3 ≤ (4 : Int) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19515909355914125788472242670494432039818157 rfl
  have hBridge42 : (q11EdgeS004G011082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (122522815215845981994584262557624328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122522815215845981994584262557624328099999999 rfl
  have hInt45 : (2 : Int) * 122522815215845981994584262557624328100000000 ≤ (156858450502489934063288269186667626786727281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225529721075777838200696282444754224160181843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G011082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 156858450502489934063288269186667626786727281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G011082E0LogDown_exact : rdn (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK) = q11EdgeS004G011082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G011082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogArgument = N3.frac (156858450502489934063288269186667626786727281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156858450502489934063288269186667626786727281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (156858450502489934063288269186667626786727281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK) = N3.frac (156858450502489934063288269186667626786727281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (122522815215845981994584262557624328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1407637344429 : Int) * 122522815215845981994584262557624328100000000 ≤ (156858450502489934063288269186667626786727281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15320007454654650068981131667969969196557056 rfl
  have hInt18 : (156858450502489934063288269186667626786727281 : Int) * 1099511627776 < ((1407637344429 : Int)+1) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107202807761191331925603130889654358903442943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK)) = N3.frac (1407637344429) 1099511627776 := root129_rdn_cert (1407637344429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082E0LogDown = N3.frac (1407637344429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1407637344429 : Int) * 1099511627776 = (1407637344429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK)) = q11EdgeS004G011082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082E0LogUp_exact : rup (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK) = q11EdgeS004G011082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G011082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogArgument = N3.frac (156858450502489934063288269186667626786727281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156858450502489934063288269186667626786727281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (156858450502489934063288269186667626786727281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK) = N3.frac (156858450502489934063288269186667626786727281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (122522815215845981994584262557624328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1407637344430 : Int)-1) * 122522815215845981994584262557624328100000000 < (156858450502489934063288269186667626786727281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15320007454654650068981131667969969196557055 rfl
  have hInt18 : (156858450502489934063288269186667626786727281 : Int) * 1099511627776 ≤ (1407637344430 : Int) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107202807761191331925603130889654358903442944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK)) = N3.frac (1407637344430) 1099511627776 := root129_rup_cert (1407637344430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082E0LogUp = N3.frac (703818672215) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1407637344430 : Int) * 549755813888 = (703818672215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082E0LogArgument / pow2z q11EdgeS004G011082E0LogK)) = q11EdgeS004G011082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082E0LogY_exact : logCoordinate q11EdgeS004G011082E0LogDown = q11EdgeS004G011082E0LogY := by
  have hBridge1 : q11EdgeS004G011082E0LogDown = N3.frac (1407637344429) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1407637344429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (308125716653 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082E0LogDown - (1 : Rat)) = N3.frac (308125716653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1407637344429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2507148972205 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082E0LogDown + (1 : Rat)) = N3.frac (2507148972205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308125716653 : Int) * 1099511627776 * (2507148972205 : Int) = (308125716653 : Int) * 1099511627776 * (2507148972205 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082E0LogDown - (1 : Rat)) / (q11EdgeS004G011082E0LogDown + (1 : Rat))) = N3.frac (308125716653) (2507148972205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082E0LogDown = ((q11EdgeS004G011082E0LogDown - (1 : Rat)) / (q11EdgeS004G011082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082E0LogDown = N3.frac (308125716653) (2507148972205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt23 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308125716653 : Int) * 2507148972205 = (308125716653 : Int) * 2507148972205 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082E0LogDown = q11EdgeS004G011082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082E0LogH0 : Rat := ((6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012 : Rat) / 6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125)
def q11EdgeS004G011082E0LogH1 : Rat := ((363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743 : Rat) / 1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125)
def q11EdgeS004G011082E0LogH2 : Rat := ((34798422551885437326641337636814376921622556966002062362448552559496609609952 : Rat) / 172113158657820598852257737729661841088483600271897295285703449135012409578125)
def q11EdgeS004G011082E0LogH3 : Rat := ((3958132002130811272516821547760329216259428358951903 : Rat) / 27381283056487015782545579831620145124803701665733125)
def q11EdgeS004G011082E0LogH4 : Rat := ((69998228772480790061883956 : Rat) / 622293800914030198393640475)
def q11EdgeS004G011082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082E0LogP1 : Rat := ((94941457262924841522409 : Rat) / 6285795968828587862562025)
def q11EdgeS004G011082E0LogP2 : Rat := ((9013880307207784140392689509409887796849163281 : Rat) / 39511230961741725515938787635815505230596972100625)
def q11EdgeS004G011082E0LogP3 : Rat := ((855790931959887679304944490655170829461746857864757047704137861463929 : Rat) / 248359536302771426915234830778732815423497258689606486703756780858603765625)
def q11EdgeS004G011082E0LogP4 : Rat := ((81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961 : Rat) / 1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625)
def q11EdgeS004G011082E0LogP5 : Rat := ((7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049 : Rat) / 9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625)
def q11EdgeS004G011082E0LogP6 : Rat := ((732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041 : Rat) / 61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625)
theorem q11EdgeS004G011082E0LogH6_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 6 0 = q11EdgeS004G011082E0LogH6 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082E0LogH5_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 5 1 = q11EdgeS004G011082E0LogH5 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94941457262924841522409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6285795968828587862562025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH6)) = q11EdgeS004G011082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 5 0 q11EdgeS004G011082E0LogH6 q11EdgeS004G011082E0LogH5 q11EdgeS004G011082E0LogH6_exact hBridge32
theorem q11EdgeS004G011082E0LogH4_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 4 2 = q11EdgeS004G011082E0LogH4 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH4 = N3.frac (69998228772480790061883956) (622293800914030198393640475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69143755657114466488182275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94941457262924841522409 : Int) * (1 : Int) * (69143755657114466488182275 : Int) = (94941457262924841522409 : Int) * 6285795968828587862562025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH5) = N3.frac (94941457262924841522409) (69143755657114466488182275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69143755657114466488182275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622293800914030198393640475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69143755657114466488182275 + (94941457262924841522409 : Int) * 9) * (622293800914030198393640475 : Int) = (69998228772480790061883956 : Int) * 9 * 69143755657114466488182275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH5)) = N3.frac (69998228772480790061883956) (622293800914030198393640475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622293800914030198393640475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622293800914030198393640475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69998228772480790061883956 : Int) * 622293800914030198393640475 = (69998228772480790061883956 : Int) * 622293800914030198393640475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH5)) = q11EdgeS004G011082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 4 1 q11EdgeS004G011082E0LogH5 q11EdgeS004G011082E0LogH4 q11EdgeS004G011082E0LogH5_exact hBridge32
theorem q11EdgeS004G011082E0LogH3_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 3 3 = q11EdgeS004G011082E0LogH3 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH3 = N3.frac (3958132002130811272516821547760329216259428358951903) (27381283056487015782545579831620145124803701665733125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E0LogH4 = N3.frac (69998228772480790061883956) (622293800914030198393640475) := rfl
  have hInt19 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (622293800914030198393640475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3911611865212430826077939975945735017829100237961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94941457262924841522409 : Int) * (69998228772480790061883956 : Int) * (3911611865212430826077939975945735017829100237961875 : Int) = (6645733845482920919840224544942028347189731570004 : Int) * 6285795968828587862562025 * 622293800914030198393640475 := rfl
  have hBridge23 : ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH4) = N3.frac (6645733845482920919840224544942028347189731570004) (3911611865212430826077939975945735017829100237961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3911611865212430826077939975945735017829100237961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27381283056487015782545579831620145124803701665733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3911611865212430826077939975945735017829100237961875 + (6645733845482920919840224544942028347189731570004 : Int) * 7) * (27381283056487015782545579831620145124803701665733125 : Int) = (3958132002130811272516821547760329216259428358951903 : Int) * 7 * 3911611865212430826077939975945735017829100237961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH4)) = N3.frac (3958132002130811272516821547760329216259428358951903) (27381283056487015782545579831620145124803701665733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27381283056487015782545579831620145124803701665733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27381283056487015782545579831620145124803701665733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3958132002130811272516821547760329216259428358951903 : Int) * 27381283056487015782545579831620145124803701665733125 = (3958132002130811272516821547760329216259428358951903 : Int) * 27381283056487015782545579831620145124803701665733125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH4)) = q11EdgeS004G011082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 3 2 q11EdgeS004G011082E0LogH4 q11EdgeS004G011082E0LogH3 q11EdgeS004G011082E0LogH4_exact hBridge32
theorem q11EdgeS004G011082E0LogH2_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 2 4 = q11EdgeS004G011082E0LogH2 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH2 = N3.frac (34798422551885437326641337636814376921622556966002062362448552559496609609952) (172113158657820598852257737729661841088483600271897295285703449135012409578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E0LogH3 = N3.frac (3958132002130811272516821547760329216259428358951903) (27381283056487015782545579831620145124803701665733125) := rfl
  have hInt19 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27381283056487015782545579831620145124803701665733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94941457262924841522409 : Int) * (3958132002130811272516821547760329216259428358951903 : Int) * (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) = (375790820321317556189790090882008703925836911622603305307862732494127694327 : Int) * 6285795968828587862562025 * 27381283056487015782545579831620145124803701665733125 := rfl
  have hBridge23 : ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH3) = N3.frac (375790820321317556189790090882008703925836911622603305307862732494127694327) (172113158657820598852257737729661841088483600271897295285703449135012409578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172113158657820598852257737729661841088483600271897295285703449135012409578125 + (375790820321317556189790090882008703925836911622603305307862732494127694327 : Int) * 5) * (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) = (34798422551885437326641337636814376921622556966002062362448552559496609609952 : Int) * 5 * 172113158657820598852257737729661841088483600271897295285703449135012409578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH3)) = N3.frac (34798422551885437326641337636814376921622556966002062362448552559496609609952) (172113158657820598852257737729661841088483600271897295285703449135012409578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34798422551885437326641337636814376921622556966002062362448552559496609609952 : Int) * 172113158657820598852257737729661841088483600271897295285703449135012409578125 = (34798422551885437326641337636814376921622556966002062362448552559496609609952 : Int) * 172113158657820598852257737729661841088483600271897295285703449135012409578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH3)) = q11EdgeS004G011082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 2 3 q11EdgeS004G011082E0LogH3 q11EdgeS004G011082E0LogH2 q11EdgeS004G011082E0LogH3_exact hBridge32
theorem q11EdgeS004G011082E0LogH1_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 1 5 = q11EdgeS004G011082E0LogH1 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH1 = N3.frac (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743) (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E0LogH2 = N3.frac (34798422551885437326641337636814376921622556966002062362448552559496609609952) (172113158657820598852257737729661841088483600271897295285703449135012409578125) := rfl
  have hInt19 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172113158657820598852257737729661841088483600271897295285703449135012409578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94941457262924841522409 : Int) * (34798422551885437326641337636814376921622556966002062362448552559496609609952 : Int) * (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) = (3303812947527031251557815497898651974046130714559977351243180681910728752019219595853765947357414368 : Int) * 6285795968828587862562025 * 172113158657820598852257737729661841088483600271897295285703449135012409578125 := rfl
  have hBridge23 : ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH2) = N3.frac (3303812947527031251557815497898651974046130714559977351243180681910728752019219595853765947357414368) (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 + (3303812947527031251557815497898651974046130714559977351243180681910728752019219595853765947357414368 : Int) * 3) * (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) = (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743 : Int) * 3 * 1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH2)) = N3.frac (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743) (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743 : Int) * 1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 = (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743 : Int) * 1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH2)) = q11EdgeS004G011082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 1 4 q11EdgeS004G011082E0LogH2 q11EdgeS004G011082E0LogH1 q11EdgeS004G011082E0LogH2_exact hBridge32
theorem q11EdgeS004G011082E0LogH0_exact : hsum (q11EdgeS004G011082E0LogY ^ 2) 0 6 = q11EdgeS004G011082E0LogH0 := by
  have hBridge1 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt2 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge6 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge8 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E0LogH0 = N3.frac (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012) (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E0LogH1 = N3.frac (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743) (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125) := rfl
  have hInt19 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94941457262924841522409 : Int) * (363926545905421659979540939862939781829300910634966409959939561563154351826651175861157854351322648743 : Int) * (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) = (34551716604923446005796900929719172024841960530012645663172985409707164532677009896147778158275343210433917645272238470181887 : Int) * 6285795968828587862562025 * 1081868198873683886183949373095123389565764339761219297826089142643730869223895868795912265211895703125 := rfl
  have hBridge23 : ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH1) = N3.frac (34551716604923446005796900929719172024841960530012645663172985409707164532677009896147778158275343210433917645272238470181887) (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 + (34551716604923446005796900929719172024841960530012645663172985409707164532677009896147778158275343210433917645272238470181887 : Int) * 1) * (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) = (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012 : Int) * 1 * 6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH1)) = N3.frac (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012) (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012 : Int) * 6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 = (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012 : Int) * 6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082E0LogY ^ 2) * q11EdgeS004G011082E0LogH1)) = q11EdgeS004G011082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 0 5 q11EdgeS004G011082E0LogH1 q11EdgeS004G011082E0LogH0 q11EdgeS004G011082E0LogH1_exact hBridge32
theorem q11EdgeS004G011082E0LogP0_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082E0LogP0 := by
  have hBridge1 : q11EdgeS004G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082E0LogP1_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082E0LogP1 := by
  have hBridge1 : q11EdgeS004G011082E0LogP1 = N3.frac (94941457262924841522409) (6285795968828587862562025) := rfl
  have hBridge2 : q11EdgeS004G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt4 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge8 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge10 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94941457262924841522409 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 1 * 6285795968828587862562025 := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogP0 * (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94941457262924841522409 : Int) * 6285795968828587862562025 = (94941457262924841522409 : Int) * 6285795968828587862562025 := rfl
  have hBridge19 : (q11EdgeS004G011082E0LogP0 * (q11EdgeS004G011082E0LogY ^ 2)) = q11EdgeS004G011082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 0 q11EdgeS004G011082E0LogP0 q11EdgeS004G011082E0LogP1 q11EdgeS004G011082E0LogP0_exact hBridge19
theorem q11EdgeS004G011082E0LogP2_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082E0LogP2 := by
  have hBridge1 : q11EdgeS004G011082E0LogP2 = N3.frac (9013880307207784140392689509409887796849163281) (39511230961741725515938787635815505230596972100625) := rfl
  have hBridge2 : q11EdgeS004G011082E0LogP1 = N3.frac (94941457262924841522409) (6285795968828587862562025) := rfl
  have hBridge3 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt4 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge8 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge10 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge9.trans hBridge8
  have hInt11 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39511230961741725515938787635815505230596972100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94941457262924841522409 : Int) * (94941457262924841522409 : Int) * (39511230961741725515938787635815505230596972100625 : Int) = (9013880307207784140392689509409887796849163281 : Int) * 6285795968828587862562025 * 6285795968828587862562025 := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogP1 * (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (9013880307207784140392689509409887796849163281) (39511230961741725515938787635815505230596972100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39511230961741725515938787635815505230596972100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39511230961741725515938787635815505230596972100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9013880307207784140392689509409887796849163281 : Int) * 39511230961741725515938787635815505230596972100625 = (9013880307207784140392689509409887796849163281 : Int) * 39511230961741725515938787635815505230596972100625 := rfl
  have hBridge19 : (q11EdgeS004G011082E0LogP1 * (q11EdgeS004G011082E0LogY ^ 2)) = q11EdgeS004G011082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 1 q11EdgeS004G011082E0LogP1 q11EdgeS004G011082E0LogP2 q11EdgeS004G011082E0LogP1_exact hBridge19
theorem q11EdgeS004G011082E0LogP3_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082E0LogP3 := by
  have hBridge1 : q11EdgeS004G011082E0LogP3 = N3.frac (855790931959887679304944490655170829461746857864757047704137861463929) (248359536302771426915234830778732815423497258689606486703756780858603765625) := rfl
  have hBridge2 : q11EdgeS004G011082E0LogP2 = N3.frac (9013880307207784140392689509409887796849163281) (39511230961741725515938787635815505230596972100625) := rfl
  have hBridge3 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt4 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge8 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge10 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge9.trans hBridge8
  have hInt11 : (39511230961741725515938787635815505230596972100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (248359536302771426915234830778732815423497258689606486703756780858603765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9013880307207784140392689509409887796849163281 : Int) * (94941457262924841522409 : Int) * (248359536302771426915234830778732815423497258689606486703756780858603765625 : Int) = (855790931959887679304944490655170829461746857864757047704137861463929 : Int) * 39511230961741725515938787635815505230596972100625 * 6285795968828587862562025 := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogP2 * (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (855790931959887679304944490655170829461746857864757047704137861463929) (248359536302771426915234830778732815423497258689606486703756780858603765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248359536302771426915234830778732815423497258689606486703756780858603765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (248359536302771426915234830778732815423497258689606486703756780858603765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (855790931959887679304944490655170829461746857864757047704137861463929 : Int) * 248359536302771426915234830778732815423497258689606486703756780858603765625 = (855790931959887679304944490655170829461746857864757047704137861463929 : Int) * 248359536302771426915234830778732815423497258689606486703756780858603765625 := rfl
  have hBridge19 : (q11EdgeS004G011082E0LogP2 * (q11EdgeS004G011082E0LogY ^ 2)) = q11EdgeS004G011082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 2 q11EdgeS004G011082E0LogP2 q11EdgeS004G011082E0LogP3 q11EdgeS004G011082E0LogP2_exact hBridge19
theorem q11EdgeS004G011082E0LogP4_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082E0LogP4 := by
  have hBridge1 : q11EdgeS004G011082E0LogP4 = N3.frac (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961) (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625) := rfl
  have hBridge2 : q11EdgeS004G011082E0LogP3 = N3.frac (855790931959887679304944490655170829461746857864757047704137861463929) (248359536302771426915234830778732815423497258689606486703756780858603765625) := rfl
  have hBridge3 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt4 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge8 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge10 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge9.trans hBridge8
  have hInt11 : (248359536302771426915234830778732815423497258689606486703756780858603765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (855790931959887679304944490655170829461746857864757047704137861463929 : Int) * (94941457262924841522409 : Int) * (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 : Int) = (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961 : Int) * 248359536302771426915234830778732815423497258689606486703756780858603765625 * 6285795968828587862562025 := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogP3 * (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961) (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961 : Int) * 1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 = (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961 : Int) * 1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 := rfl
  have hBridge19 : (q11EdgeS004G011082E0LogP3 * (q11EdgeS004G011082E0LogY ^ 2)) = q11EdgeS004G011082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 3 q11EdgeS004G011082E0LogP3 q11EdgeS004G011082E0LogP4 q11EdgeS004G011082E0LogP3_exact hBridge19
theorem q11EdgeS004G011082E0LogP5_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082E0LogP5 := by
  have hBridge1 : q11EdgeS004G011082E0LogP5 = N3.frac (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049) (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625) := rfl
  have hBridge2 : q11EdgeS004G011082E0LogP4 = N3.frac (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961) (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625) := rfl
  have hBridge3 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt4 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge8 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge10 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge9.trans hBridge8
  have hInt11 : (1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81250038192668296991428348680269286510350295033596989094671914037759299006107515629798684961 : Int) * (94941457262924841522409 : Int) * (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 : Int) = (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049 : Int) * 1561137372112097959861398806775069826213224155499594946357992990827894472184553923226424625125390625 * 6285795968828587862562025 := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogP4 * (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049) (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049 : Int) * 9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 = (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049 : Int) * 9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 := rfl
  have hBridge19 : (q11EdgeS004G011082E0LogP4 * (q11EdgeS004G011082E0LogY ^ 2)) = q11EdgeS004G011082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 4 q11EdgeS004G011082E0LogP4 q11EdgeS004G011082E0LogP5 q11EdgeS004G011082E0LogP4_exact hBridge19
theorem q11EdgeS004G011082E0LogP6_exact : (q11EdgeS004G011082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082E0LogP6 := by
  have hBridge1 : q11EdgeS004G011082E0LogP6 = N3.frac (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041) (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625) := rfl
  have hBridge2 : q11EdgeS004G011082E0LogP5 = N3.frac (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049) (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625) := rfl
  have hBridge3 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hInt4 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge8 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge10 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge9.trans hBridge8
  have hInt11 : (9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7713997028680228249571914489214522516290556789497655968058427749725337284440491060547433977232783415027517412791049 : Int) * (94941457262924841522409 : Int) * (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 : Int) = (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041 : Int) * 9812991000409880478441866362924165106055753991500044517659900850781674003795078903834306855068511125788130199819691416015625 * 6285795968828587862562025 := rfl
  have hBridge15 : (q11EdgeS004G011082E0LogP5 * (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041) (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041 : Int) * 61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 = (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041 : Int) * 61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 := rfl
  have hBridge19 : (q11EdgeS004G011082E0LogP5 * (q11EdgeS004G011082E0LogY ^ 2)) = q11EdgeS004G011082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0LogY ^ 2) 5 q11EdgeS004G011082E0LogP5 q11EdgeS004G011082E0LogP6 q11EdgeS004G011082E0LogP5_exact hBridge19
def q11EdgeS004G011082E0LogPositive : QI := ⟨((1795877324129 : Rat) / 1099511627776), ((1795877324137 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082E0LogPositive_exact : logPos q11EdgeS004G011082E0LogArgument q11EdgeS004G011082E0LogK = q11EdgeS004G011082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082E0LogArgument q11EdgeS004G011082E0LogK q11EdgeS004G011082E0LogDown q11EdgeS004G011082E0LogUp q11EdgeS004G011082E0LogY q11EdgeS004G011082E0LogH0 q11EdgeS004G011082E0LogP6 q11EdgeS004G011082E0LogPositive
    q11EdgeS004G011082E0LogDown_exact q11EdgeS004G011082E0LogUp_exact q11EdgeS004G011082E0LogY_exact q11EdgeS004G011082E0LogH0_exact q11EdgeS004G011082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E0LogDown = N3.frac (1407637344429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082E0LogUp = N3.frac (703818672215) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082E0LogY = N3.frac (308125716653) (2507148972205) := rfl
  have hBridge7 : q11EdgeS004G011082E0LogH0 = N3.frac (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012) (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125) := rfl
  have hBridge8 : q11EdgeS004G011082E0LogP6 = N3.frac (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041) (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1407637344429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1407637344428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2507148972205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507148972204 rfl
  have hInt15 : (0 : Int) * 2507148972205 ≤ (308125716653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308125716653 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G011082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308125716653 : Int) * (6834954479888970617566010290436165590521479476639543496401484275001407249162666690253322428720753553381608146120318389769010012 : Int) * (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) = (2106025247406421947407986911274616194528809807729390711987472668847718741231756008106876543463860698649904301612945845412111193077832129836 : Int) * 2507148972205 * 6800402763284047171560213389506446418496637516109530850738311289591700084629989680357174650562478210171174228475046151298828125 := rfl
  have hBridge21 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0) = N3.frac (2106025247406421947407986911274616194528809807729390711987472668847718741231756008106876543463860698649904301612945845412111193077832129836) (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2106025247406421947407986911274616194528809807729390711987472668847718741231756008106876543463860698649904301612945845412111193077832129836 : Int) * (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) = (4212050494812843894815973822549232389057619615458781423974945337695437482463512016213753086927721397299808603225891690824222386155664259672 : Int) * 1 * 17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) = N3.frac (4212050494812843894815973822549232389057619615458781423974945337695437482463512016213753086927721397299808603225891690824222386155664259672) (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (154647114368194440349084929220689996271370343392330331231343801136667491443448952707001046242728225334843269824176834165830810432361048252196079286636378173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308125716653 : Int) * (732378119224773103377000114003650848028870520818833802585187738807299023025160932573000210893413231459599834259000806062321268646968117041 : Int) * (154647114368194440349084929220689996271370343392330331231343801136667491443448952707001046242728225334843269824176834165830810432361048252196079286636378173828125 : Int) = (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * 2507148972205 * 61682459272527638297121804762776587930252890798955080447273082759988667110464497739209660416696708738462807439745530462512531021449801345429931640625 := rfl
  have hBridge31 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) = N3.frac (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773) (154647114368194440349084929220689996271370343392330331231343801136667491443448952707001046242728225334843269824176834165830810432361048252196079286636378173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2507148972205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (308125716653 : Int) * (308125716653 : Int) * (6285795968828587862562025 : Int) = (94941457262924841522409 : Int) * 2507148972205 * 2507148972205 := rfl
  have hBridge36 : (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) = N3.frac (94941457262924841522409) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G011082E0LogY ^ 2) = (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogY) := pow_two q11EdgeS004G011082E0LogY
  have hBridge38 : (q11EdgeS004G011082E0LogY ^ 2) = N3.frac (94941457262924841522409) (6285795968828587862562025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6285795968828587862562025 - (94941457262924841522409 : Int) * 1) * (6285795968828587862562025 : Int) = (6190854511565663021039616 : Int) * 1 * 6285795968828587862562025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2)) = N3.frac (6190854511565663021039616) (6285795968828587862562025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (154647114368194440349084929220689996271370343392330331231343801136667491443448952707001046242728225334843269824176834165830810432361048252196079286636378173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6285795968828587862562025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152311304794922723362688471123857596723082407063065698529303398260946618021388077393368099963268423894048874555116298864280432001867408915092720530227200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6190854511565663021039616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * 6285795968828587862562025 * (152311304794922723362688471123857596723082407063065698529303398260946618021388077393368099963268423894048874555116298864280432001867408915092720530227200000000000 : Int) = (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * 154647114368194440349084929220689996271370343392330331231343801136667491443448952707001046242728225334843269824176834165830810432361048252196079286636378173828125 * (6190854511565663021039616 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))) = N3.frac (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773) (152311304794922723362688471123857596723082407063065698529303398260946618021388077393368099963268423894048874555116298864280432001867408915092720530227200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (152311304794922723362688471123857596723082407063065698529303398260946618021388077393368099963268423894048874555116298864280432001867408915092720530227200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * (76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 : Int) = (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * 1 * 152311304794922723362688471123857596723082407063065698529303398260946618021388077393368099963268423894048874555116298864280432001867408915092720530227200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2)))) = N3.frac (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773) (76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G011082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G011082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G011082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((703818672215 : Int) * 1099511627776 - (1407637344429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G011082E0LogUp - q11EdgeS004G011082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1407637344429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1407637344429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1407637344429 : Int) = (1 : Int) * 1099511627776 * (1407637344429 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G011082E0LogUp - q11EdgeS004G011082E0LogDown) / q11EdgeS004G011082E0LogDown) = N3.frac (1) (1407637344429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (651553914956058316607056237585390830426519185769781043708686759227382754869271219960519094287314924435653518930219722919421848007988360359007748934860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4212050494812843894815973822549232389057619615458781423974945337695437482463512016213753086927721397299808603225891690824222386155664259672 : Int) * 76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 - (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * 17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625) * (651553914956058316607056237585390830426519185769781043708686759227382754869271219960519094287314924435653518930219722919421848007988360359007748934860800000000000 : Int) = (160964146965689548716675493837067997829970555736264651140924108046815016729336071457939320351846933800419515218679040179789398684455885203820783490699624916178127 : Int) * 17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 * 76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) = N3.frac (160964146965689548716675493837067997829970555736264651140924108046815016729336071457939320351846933800419515218679040179789398684455885203820783490699624916178127) (651553914956058316607056237585390830426519185769781043708686759227382754869271219960519094287314924435653518930219722919421848007988360359007748934860800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G011082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (651553914956058316607056237585390830426519185769781043708686759227382754869271219960519094287314924435653518930219722919421848007988360359007748934860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6362831200742756998115783570169832328383976423533018004967644133079909715520226757426944280149559808941928895802926981634978984453011331630935048192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((160964146965689548716675493837067997829970555736264651140924108046815016729336071457939320351846933800419515218679040179789398684455885203820783490699624916178127 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 651553914956058316607056237585390830426519185769781043708686759227382754869271219960519094287314924435653518930219722919421848007988360359007748934860800000000000) * (6362831200742756998115783570169832328383976423533018004967644133079909715520226757426944280149559808941928895802926981634978984453011331630935048192000000000000000000000 : Int) = (10392672512059198807460814924872888999672984027390704077983241651035325240024266934260295280535465767955922620588709405778516994165339165999284922786243571309850514332503 : Int) * 651553914956058316607056237585390830426519185769781043708686759227382754869271219960519094287314924435653518930219722919421848007988360359007748934860800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogK : Rat) * L2.lo)) = N3.frac (10392672512059198807460814924872888999672984027390704077983241651035325240024266934260295280535465767955922620588709405778516994165339165999284922786243571309850514332503) (6362831200742756998115783570169832328383976423533018004967644133079909715520226757426944280149559808941928895802926981634978984453011331630935048192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1172797046920904969892701227653703494767734534385605878675636166609288958764688195928934369717166863984176334074395501254959326414379048646213948082749440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4212050494812843894815973822549232389057619615458781423974945337695437482463512016213753086927721397299808603225891690824222386155664259672 : Int) * 76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 + (225664532847109489269357014564637618607286921661448521801262096102547590936894460399713501219853089340761764147654644583657407882571190718900106783773 : Int) * 17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625) * (1172797046920904969892701227653703494767734534385605878675636166609288958764688195928934369717166863984176334074395501254959326414379048646213948082749440000000000 : Int) = (289735464545191655301706861176218592142537838978380809240836008955745902672763394425147126013635656678326602545317734659368680685197241529660602957401448138060837 : Int) * 17049622798547640776649926305771566470355748049762454402633296415117178981278690144827246902455397269768367444039195802718797859414697265625 * 76155652397461361681344235561928798361541203531532849264651699130473309010694038696684049981634211947024437277558149432140216000933704457546360265113600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) = N3.frac (289735464545191655301706861176218592142537838978380809240836008955745902672763394425147126013635656678326602545317734659368680685197241529660602957401448138060837) (1172797046920904969892701227653703494767734534385605878675636166609288958764688195928934369717166863984176334074395501254959326414379048646213948082749440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1172797046920904969892701227653703494767734534385605878675636166609288958764688195928934369717166863984176334074395501254959326414379048646213948082749440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1407637344429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (390932348973634989964233742551234498255911511461868626225212055536429652921562731976311456572388954661392111358131833751653108804793016215404649360916480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((289735464545191655301706861176218592142537838978380809240836008955745902672763394425147126013635656678326602545317734659368680685197241529660602957401448138060837 : Int) * 1407637344429 + (1 : Int) * 1172797046920904969892701227653703494767734534385605878675636166609288958764688195928934369717166863984176334074395501254959326414379048646213948082749440000000000) * (390932348973634989964233742551234498255911511461868626225212055536429652921562731976311456572388954661392111358131833751653108804793016215404649360916480000000000 : Int) = (96578488182008274115623737681539810318987714286918613915656335632513349978953756584315514093893961639857539926118056203239480536034537286195000366498936046020279 : Int) * 1172797046920904969892701227653703494767734534385605878675636166609288958764688195928934369717166863984176334074395501254959326414379048646213948082749440000000000 * 1407637344429 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogUp - q11EdgeS004G011082E0LogDown) / q11EdgeS004G011082E0LogDown)) = N3.frac (96578488182008274115623737681539810318987714286918613915656335632513349978953756584315514093893961639857539926118056203239480536034537286195000366498936046020279) (390932348973634989964233742551234498255911511461868626225212055536429652921562731976311456572388954661392111358131833751653108804793016215404649360916480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G011082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (390932348973634989964233742551234498255911511461868626225212055536429652921562731976311456572388954661392111358131833751653108804793016215404649360916480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (19088493602228270994347350710509496985151929270599054014902932399239729146560680272280832840448679426825786687408780944904936953359033994892805144576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((96578488182008274115623737681539810318987714286918613915656335632513349978953756584315514093893961639857539926118056203239480536034537286195000366498936046020279 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 390932348973634989964233742551234498255911511461868626225212055536429652921562731976311456572388954661392111358131833751653108804793016215404649360916480000000000) * (19088493602228270994347350710509496985151929270599054014902932399239729146560680272280832840448679426825786687408780944904936953359033994892805144576000000000000000000000 : Int) = (31178017536304283184413709719796708092814550145173200721626174847019456051801440344803580235582419121424332984229771283970737776835727938984467878206814069825265024380411 : Int) * 390932348973634989964233742551234498255911511461868626225212055536429652921562731976311456572388954661392111358131833751653108804793016215404649360916480000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogUp - q11EdgeS004G011082E0LogDown) / q11EdgeS004G011082E0LogDown)) + ((q11EdgeS004G011082E0LogK : Rat) * L2.hi)) = N3.frac (31178017536304283184413709719796708092814550145173200721626174847019456051801440344803580235582419121424332984229771283970737776835727938984467878206814069825265024380411) (19088493602228270994347350710509496985151929270599054014902932399239729146560680272280832840448679426825786687408780944904936953359033994892805144576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6362831200742756998115783570169832328383976423533018004967644133079909715520226757426944280149559808941928895802926981634978984453011331630935048192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1795877324129 : Int) * 6362831200742756998115783570169832328383976423533018004967644133079909715520226757426944280149559808941928895802926981634978984453011331630935048192000000000000000000000 ≤ (10392672512059198807460814924872888999672984027390704077983241651035325240024266934260295280535465767955922620588709405778516994165339165999284922786243571309850514332503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2686195411376538465764545943393805312501251673204496038337979099285192326463375347786933823666628637047363449978136759386877901521387359466522966541271476961191634403328 rfl
  have hInt114 : (10392672512059198807460814924872888999672984027390704077983241651035325240024266934260295280535465767955922620588709405778516994165339165999284922786243571309850514332503 : Int) * 1099511627776 < ((1795877324129 : Int)+1) * 6362831200742756998115783570169832328383976423533018004967644133079909715520226757426944280149559808941928895802926981634978984453011331630935048192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3676635789366218532351237626776027015882724750328521966629665033794717389056851409640010456482931171894565445824790222248101082931623972164412081650728523038808365596671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogK : Rat) * L2.lo))) = N3.frac (1795877324129) 1099511627776 := root129_rdn_cert (1795877324129 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19088493602228270994347350710509496985151929270599054014902932399239729146560680272280832840448679426825786687408780944904936953359033994892805144576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1795877324137 : Int)-1) * 19088493602228270994347350710509496985151929270599054014902932399239729146560680272280832840448679426825786687408780944904936953359033994892805144576000000000000000000000 < (31178017536304283184413709719796708092814550145173200721626174847019456051801440344803580235582419121424332984229771283970737776835727938984467878206814069825265024380411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13732698957198590513897548026832457515199652870367648888406684951494395720797232791360568922368142678710555113183611066100445116744691948357559602220470847106024457895935 rfl
  have hInt118 : (31178017536304283184413709719796708092814550145173200721626174847019456051801440344803580235582419121424332984229771283970737776835727938984467878206814069825265024380411 : Int) * 1099511627776 ≤ (1795877324137 : Int) * 19088493602228270994347350710509496985151929270599054014902932399239729146560680272280832840448679426825786687408780944904936953359033994892805144576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5355794645029680480449802683677039469952276400231405126496247447745333425763447480920263918080536748115231574225169878804491836614342046535245542355529152893975542104064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogUp - q11EdgeS004G011082E0LogDown) / q11EdgeS004G011082E0LogDown)) + ((q11EdgeS004G011082E0LogK : Rat) * L2.hi))) = N3.frac (1795877324137) 1099511627776 := root129_rup_cert (1795877324137 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G011082E0LogPositive.lo = N3.frac (1795877324129) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G011082E0LogPositive.hi = N3.frac (1795877324137) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1795877324129 : Int) * 1099511627776 = (1795877324129 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogK : Rat) * L2.lo))) = q11EdgeS004G011082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1795877324137 : Int) * 1099511627776 = (1795877324137 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082E0LogY * q11EdgeS004G011082E0LogP6) / ((1 : Rat) - (q11EdgeS004G011082E0LogY ^ 2))))) + ((q11EdgeS004G011082E0LogUp - q11EdgeS004G011082E0LogDown) / q11EdgeS004G011082E0LogDown)) + ((q11EdgeS004G011082E0LogK : Rat) * L2.hi))) = q11EdgeS004G011082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G011082E0LogValue : QI := ⟨((1795877324129 : Rat) / 1099511627776), ((1795877324137 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082E0LogValue_exact : logI q11EdgeS004G011082E0LogArgument = q11EdgeS004G011082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082E0LogArgument q11EdgeS004G011082E0LogK q11EdgeS004G011082E0LogPositive q11EdgeS004G011082E0LogValue q11EdgeS004G011082E0LogK_exact q11EdgeS004G011082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E0LogArgument = N3.frac (156858450502489934063288269186667626786727281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (156858450502489934063288269186667626786727281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156858450502489934063288269186667626786727280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082E0LogPositive.lo = N3.frac (1795877324129) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082E0LogPositive.hi = N3.frac (1795877324137) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082E0LogValue.lo = N3.frac (1795877324129) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082E0LogValue.hi = N3.frac (1795877324137) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1795877324129 : Int) * 1099511627776 = (1795877324129 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082E0LogPositive.lo = q11EdgeS004G011082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1795877324137 : Int) * 1099511627776 = (1795877324137 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082E0LogPositive.hi = q11EdgeS004G011082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082E0AtanMagnitude : Rat := ((11951717916080513920409 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082E0AtanReduced : Rat := ((3743646532050000000000 : Rat) / 11951717916080513920409)
def q11EdgeS004G011082E0AtanRatio : Rat := ((3022868212119486079591 : Rat) / 51550518196372055681636)
def q11EdgeS004G011082E0AtanDown : Rat := ((64474206365 : Rat) / 1099511627776)
def q11EdgeS004G011082E0AtanUp : Rat := ((32237103183 : Rat) / 549755813888)
def q11EdgeS004G011082E0AtanIndex : Nat := 1
theorem q11EdgeS004G011082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082E0AtanArgument = q11EdgeS004G011082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082E0AtanArgument = N3.frac (11951717916080513920409) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (11951717916080513920409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11951717916080513920409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082E0AtanMagnitude = N3.frac (11951717916080513920409) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11951717916080513920409 : Int) * 3743646532050000000000 = (11951717916080513920409 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082E0AtanArgument = q11EdgeS004G011082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082E0AtanMagnitude = q11EdgeS004G011082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G011082E0AtanMagnitude = N3.frac (11951717916080513920409) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (11951717916080513920409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8208071384030513920408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (11951717916080513920409 : Int) = (3743646532050000000000 : Int) * 1 * (11951717916080513920409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082E0AtanMagnitude) = N3.frac (3743646532050000000000) (11951717916080513920409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082E0AtanReduced = N3.frac (3743646532050000000000) (11951717916080513920409) := rfl
  have hInt14 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 11951717916080513920409 = (3743646532050000000000 : Int) * 11951717916080513920409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082E0AtanMagnitude) = q11EdgeS004G011082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082E0AtanIndex_exact : atIdx q11EdgeS004G011082E0AtanReduced = q11EdgeS004G011082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G011082E0AtanReduced = N3.frac (3743646532050000000000) (11951717916080513920409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11951717916080513920409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11951717916080513920408 rfl
  have hInt12 : (1 : Int) * 11951717916080513920409 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17997454340319486079591 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11951717916080513920409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11951717916080513920408 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3743646532050000000000 : Int) * 8 < (3 : Int) * 11951717916080513920409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5905981491841541761226 rfl
  have hBridge25 : q11EdgeS004G011082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G011082E0AtanIndex]
theorem q11EdgeS004G011082E0AtanRatio_exact : (q11EdgeS004G011082E0AtanReduced - (q11EdgeS004G011082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082E0AtanReduced * ((q11EdgeS004G011082E0AtanIndex : Rat) / 4)) = q11EdgeS004G011082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G011082E0AtanReduced = N3.frac (3743646532050000000000) (11951717916080513920409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G011082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G011082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47806871664322055681636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 4 - (1 : Int) * 11951717916080513920409) * (47806871664322055681636 : Int) = (3022868212119486079591 : Int) * 11951717916080513920409 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082E0AtanReduced - ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3022868212119486079591) (47806871664322055681636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (1 : Int) * (11951717916080513920409 : Int) = (935911633012500000000 : Int) * 11951717916080513920409 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082E0AtanReduced * ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (935911633012500000000) (11951717916080513920409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11951717916080513920409 + (935911633012500000000 : Int) * 1) * (11951717916080513920409 : Int) = (12887629549093013920409 : Int) * 1 * 11951717916080513920409 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082E0AtanReduced * ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12887629549093013920409) (11951717916080513920409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47806871664322055681636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11951717916080513920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51550518196372055681636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12887629549093013920409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3022868212119486079591 : Int) * 11951717916080513920409 * (51550518196372055681636 : Int) = (3022868212119486079591 : Int) * 47806871664322055681636 * (12887629549093013920409 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082E0AtanReduced - ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082E0AtanReduced * ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3022868212119486079591) (51550518196372055681636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082E0AtanRatio = N3.frac (3022868212119486079591) (51550518196372055681636) := rfl
  have hInt35 : (51550518196372055681636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51550518196372055681636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3022868212119486079591 : Int) * 51550518196372055681636 = (3022868212119486079591 : Int) * 51550518196372055681636 := rfl
  have hBridge38 : ((q11EdgeS004G011082E0AtanReduced - ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082E0AtanReduced * ((q11EdgeS004G011082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082E0AtanDown_exact : rdn q11EdgeS004G011082E0AtanRatio = q11EdgeS004G011082E0AtanDown := by
  have hBridge1 : q11EdgeS004G011082E0AtanRatio = N3.frac (3022868212119486079591) (51550518196372055681636) := rfl
  have hInt2 : 0 < (51550518196372055681636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64474206365 : Int) * 51550518196372055681636 ≤ (3022868212119486079591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44243478042602897506476 rfl
  have hInt4 : (3022868212119486079591 : Int) * 1099511627776 < ((64474206365 : Int)+1) * 51550518196372055681636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7307040153769158175159 rfl
  have hBridge5 : (rdn q11EdgeS004G011082E0AtanRatio) = N3.frac (64474206365) 1099511627776 := root129_rdn_cert (64474206365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64474206365 : Int) * 1099511627776 = (64474206365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082E0AtanRatio) = q11EdgeS004G011082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082E0AtanUp_exact : rup q11EdgeS004G011082E0AtanRatio = q11EdgeS004G011082E0AtanUp := by
  have hBridge1 : q11EdgeS004G011082E0AtanRatio = N3.frac (3022868212119486079591) (51550518196372055681636) := rfl
  have hInt2 : 0 < (51550518196372055681636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64474206366 : Int)-1) * 51550518196372055681636 < (3022868212119486079591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44243478042602897506475 rfl
  have hInt4 : (3022868212119486079591 : Int) * 1099511627776 ≤ (64474206366 : Int) * 51550518196372055681636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7307040153769158175160 rfl
  have hBridge5 : (rup q11EdgeS004G011082E0AtanRatio) = N3.frac (64474206366) 1099511627776 := root129_rup_cert (64474206366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082E0AtanUp = N3.frac (32237103183) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64474206366 : Int) * 549755813888 = (32237103183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082E0AtanRatio) = q11EdgeS004G011082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082E0AtanH0 : Rat := ((1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G011082E0AtanH1 : Rat := ((492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G011082E0AtanH2 : Rat := ((1221425737667633472258244199225464995440700990704787813731239576521174920893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G011082E0AtanH3 : Rat := ((144302794020852229075982562493387518782242660818799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G011082E0AtanH4 : Rat := ((13260771706183351463148911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082E0AtanP1 : Rat := ((4156923286396606513225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082E0AtanP2 : Rat := ((17280011208986363496565835641032492099900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082E0AtanP3 : Rat := ((71831680983829791869419901621202098827936275779127695250248265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082E0AtanP4 : Rat := ((298598787382694363816612331721212237615329101259573374712520468102907202195134875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082E0AtanP5 : Rat := ((1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082E0AtanP6 : Rat := ((5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082E0AtanH6_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 6 0 = q11EdgeS004G011082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082E0AtanH5_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 5 1 = q11EdgeS004G011082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4156923286396606513225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH6)) = q11EdgeS004G011082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E0AtanDown ^ 2) 5 0 q11EdgeS004G011082E0AtanH6 q11EdgeS004G011082E0AtanH5 q11EdgeS004G011082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7a95895391723efb : q11EdgeS004G011082E0AtanH4 = N3.frac (13260771706183351463148911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanH4_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 4 2 = q11EdgeS004G011082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH4 = N3.frac (13260771706183351463148911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a95895391723efb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4156923286396606513225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4156923286396606513225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH5) = N3.frac (-4156923286396606513225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4156923286396606513225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260771706183351463148911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH5)) = N3.frac (13260771706183351463148911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260771706183351463148911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260771706183351463148911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH5)) = q11EdgeS004G011082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E0AtanDown ^ 2) 4 1 q11EdgeS004G011082E0AtanH5 q11EdgeS004G011082E0AtanH4 q11EdgeS004G011082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_baa31b20552f017f : q11EdgeS004G011082E0AtanH3 = N3.frac (144302794020852229075982562493387518782242660818799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanH3_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 3 3 = q11EdgeS004G011082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH3 = N3.frac (144302794020852229075982562493387518782242660818799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baa31b20552f017f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E0AtanH4 = N3.frac (13260771706183351463148911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a95895391723efb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4156923286396606513225 : Int) * (13260771706183351463148911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-55124010701022832311747992217785737670665847975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH4) = N3.frac (-55124010701022832311747992217785737670665847975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-55124010701022832311747992217785737670665847975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144302794020852229075982562493387518782242660818799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH4)) = N3.frac (144302794020852229075982562493387518782242660818799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144302794020852229075982562493387518782242660818799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144302794020852229075982562493387518782242660818799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH4)) = q11EdgeS004G011082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E0AtanDown ^ 2) 3 2 q11EdgeS004G011082E0AtanH4 q11EdgeS004G011082E0AtanH3 q11EdgeS004G011082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a81a68aba3ea055c : q11EdgeS004G011082E0AtanH2 = N3.frac (1221425737667633472258244199225464995440700990704787813731239576521174920893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanH2_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 2 4 = q11EdgeS004G011082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH2 = N3.frac (1221425737667633472258244199225464995440700990704787813731239576521174920893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a81a68aba3ea055c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E0AtanH3 = N3.frac (144302794020852229075982562493387518782242660818799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baa31b20552f017f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4156923286396606513225 : Int) * (144302794020852229075982562493387518782242660818799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-599855644757373628596193757875507205549069966003224849406704194922116775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH3) = N3.frac (-599855644757373628596193757875507205549069966003224849406704194922116775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-599855644757373628596193757875507205549069966003224849406704194922116775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221425737667633472258244199225464995440700990704787813731239576521174920893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH3)) = N3.frac (1221425737667633472258244199225464995440700990704787813731239576521174920893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221425737667633472258244199225464995440700990704787813731239576521174920893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221425737667633472258244199225464995440700990704787813731239576521174920893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH3)) = q11EdgeS004G011082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E0AtanDown ^ 2) 2 3 q11EdgeS004G011082E0AtanH3 q11EdgeS004G011082E0AtanH2 q11EdgeS004G011082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d64832930bdc5217 : q11EdgeS004G011082E0AtanH1 = N3.frac (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanH1_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 1 5 = q11EdgeS004G011082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH1 = N3.frac (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d64832930bdc5217
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E0AtanH2 = N3.frac (1221425737667633472258244199225464995440700990704787813731239576521174920893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a81a68aba3ea055c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4156923286396606513225 : Int) * (1221425737667633472258244199225464995440700990704787813731239576521174920893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1015474618302947662464592794520880120468145539579005791352329874280613721288101675030737586661985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH2) = N3.frac (-1015474618302947662464592794520880120468145539579005791352329874280613721288101675030737586661985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1015474618302947662464592794520880120468145539579005791352329874280613721288101675030737586661985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH2)) = N3.frac (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH2)) = q11EdgeS004G011082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E0AtanDown ^ 2) 1 4 q11EdgeS004G011082E0AtanH2 q11EdgeS004G011082E0AtanH1 q11EdgeS004G011082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5a0cacccc02b21a : q11EdgeS004G011082E0AtanH0 = N3.frac (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanH0_exact : hsum (-q11EdgeS004G011082E0AtanDown ^ 2) 0 6 = q11EdgeS004G011082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge8 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (-4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E0AtanH0 = N3.frac (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5a0cacccc02b21a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E0AtanH1 = N3.frac (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d64832930bdc5217
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4156923286396606513225 : Int) * (492397530679427281370785421330645658352756599124807784066414281532652142934039865380273504495687071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2046858761445498734837259537343090246954984223589352089705736399262960742327319353847458048058565935323921117280023013975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH1) = N3.frac (-2046858761445498734837259537343090246954984223589352089705736399262960742327319353847458048058565935323921117280023013975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2046858761445498734837259537343090246954984223589352089705736399262960742327319353847458048058565935323921117280023013975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH1)) = N3.frac (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082E0AtanDown ^ 2)) * q11EdgeS004G011082E0AtanH1)) = q11EdgeS004G011082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E0AtanDown ^ 2) 0 5 q11EdgeS004G011082E0AtanH1 q11EdgeS004G011082E0AtanH0 q11EdgeS004G011082E0AtanH1_exact hBridge33
theorem q11EdgeS004G011082E0AtanP0_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2838b46c415675a : q11EdgeS004G011082E0AtanP1 = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanP1_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP1 = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2838b46c415675a
  have hBridge2 : q11EdgeS004G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge10 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4156923286396606513225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0AtanP0 * (q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4156923286396606513225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4156923286396606513225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E0AtanP0 * (q11EdgeS004G011082E0AtanDown ^ 2)) = q11EdgeS004G011082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0AtanDown ^ 2) 0 q11EdgeS004G011082E0AtanP0 q11EdgeS004G011082E0AtanP1 q11EdgeS004G011082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ec46d624acc1e1a : q11EdgeS004G011082E0AtanP2 = N3.frac (17280011208986363496565835641032492099900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanP2_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP2 = N3.frac (17280011208986363496565835641032492099900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ec46d624acc1e1a
  have hBridge2 : q11EdgeS004G011082E0AtanP1 = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2838b46c415675a
  have hBridge3 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge10 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4156923286396606513225 : Int) * (4156923286396606513225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17280011208986363496565835641032492099900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0AtanP1 * (q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (17280011208986363496565835641032492099900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17280011208986363496565835641032492099900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17280011208986363496565835641032492099900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E0AtanP1 * (q11EdgeS004G011082E0AtanDown ^ 2)) = q11EdgeS004G011082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0AtanDown ^ 2) 1 q11EdgeS004G011082E0AtanP1 q11EdgeS004G011082E0AtanP2 q11EdgeS004G011082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_947214ee42ea816f : q11EdgeS004G011082E0AtanP3 = N3.frac (71831680983829791869419901621202098827936275779127695250248265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanP3_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP3 = N3.frac (71831680983829791869419901621202098827936275779127695250248265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_947214ee42ea816f
  have hBridge2 : q11EdgeS004G011082E0AtanP2 = N3.frac (17280011208986363496565835641032492099900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ec46d624acc1e1a
  have hBridge3 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge10 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17280011208986363496565835641032492099900625 : Int) * (4156923286396606513225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (71831680983829791869419901621202098827936275779127695250248265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0AtanP2 * (q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (71831680983829791869419901621202098827936275779127695250248265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71831680983829791869419901621202098827936275779127695250248265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (71831680983829791869419901621202098827936275779127695250248265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E0AtanP2 * (q11EdgeS004G011082E0AtanDown ^ 2)) = q11EdgeS004G011082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0AtanDown ^ 2) 2 q11EdgeS004G011082E0AtanP2 q11EdgeS004G011082E0AtanP3 q11EdgeS004G011082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8adf916f8a3bf901 : q11EdgeS004G011082E0AtanP4 = N3.frac (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanP4_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP4 = N3.frac (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8adf916f8a3bf901
  have hBridge2 : q11EdgeS004G011082E0AtanP3 = N3.frac (71831680983829791869419901621202098827936275779127695250248265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_947214ee42ea816f
  have hBridge3 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge10 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71831680983829791869419901621202098827936275779127695250248265625 : Int) * (4156923286396606513225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0AtanP3 * (q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E0AtanP3 * (q11EdgeS004G011082E0AtanDown ^ 2)) = q11EdgeS004G011082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0AtanDown ^ 2) 3 q11EdgeS004G011082E0AtanP3 q11EdgeS004G011082E0AtanP4 q11EdgeS004G011082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87377679ebfc9bc2 : q11EdgeS004G011082E0AtanP5 = N3.frac (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanP5_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP5 = N3.frac (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87377679ebfc9bc2
  have hBridge2 : q11EdgeS004G011082E0AtanP4 = N3.frac (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8adf916f8a3bf901
  have hBridge3 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge10 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298598787382694363816612331721212237615329101259573374712520468102907202195134875390625 : Int) * (4156923286396606513225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0AtanP4 * (q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E0AtanP4 * (q11EdgeS004G011082E0AtanDown ^ 2)) = q11EdgeS004G011082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0AtanDown ^ 2) 4 q11EdgeS004G011082E0AtanP4 q11EdgeS004G011082E0AtanP5 q11EdgeS004G011082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_856e4c3fee2f229d : q11EdgeS004G011082E0AtanP6 = N3.frac (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanP6_exact : (q11EdgeS004G011082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G011082E0AtanP6 = N3.frac (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_856e4c3fee2f229d
  have hBridge2 : q11EdgeS004G011082E0AtanP5 = N3.frac (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87377679ebfc9bc2
  have hBridge3 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64474206365 : Int) * (64474206365 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4156923286396606513225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E0AtanDown ^ 2) = (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanDown) := pow_two q11EdgeS004G011082E0AtanDown
  have hBridge10 : (q11EdgeS004G011082E0AtanDown ^ 2) = N3.frac (4156923286396606513225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1241252252560911418287295170705829830906813699910188355429512241404374322707805335370349917581020641103515625 : Int) * (4156923286396606513225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E0AtanP5 * (q11EdgeS004G011082E0AtanDown ^ 2)) = N3.frac (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E0AtanP5 * (q11EdgeS004G011082E0AtanDown ^ 2)) = q11EdgeS004G011082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E0AtanDown ^ 2) 5 q11EdgeS004G011082E0AtanP5 q11EdgeS004G011082E0AtanP6 q11EdgeS004G011082E0AtanP5_exact hBridge19
def q11EdgeS004G011082E0AtanSeries : QI := ⟨((1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535 : Rat) / (9009 * 2 ^ 520)), ((1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G011082E0AtanShifted : QI := ⟨((4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082E0AtanPositive : QI := ⟨((18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082E0AtanValue : QI := ⟨((348337869453 : Rat) / 274877906944), ((696675738907 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0cd7d25b15dc5e11 : q11EdgeS004G011082E0AtanSeries.lo = N3.frac (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fe84171eb16bcea : q11EdgeS004G011082E0AtanSeries.hi = N3.frac (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanSeries_exact : atser q11EdgeS004G011082E0AtanRatio = q11EdgeS004G011082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082E0AtanRatio q11EdgeS004G011082E0AtanDown q11EdgeS004G011082E0AtanUp q11EdgeS004G011082E0AtanH0 q11EdgeS004G011082E0AtanP6 q11EdgeS004G011082E0AtanSeries
    q11EdgeS004G011082E0AtanDown_exact q11EdgeS004G011082E0AtanUp_exact q11EdgeS004G011082E0AtanH0_exact q11EdgeS004G011082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E0AtanDown = N3.frac (64474206365) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082E0AtanUp = N3.frac (32237103183) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082E0AtanH0 = N3.frac (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5a0cacccc02b21a
  have hBridge7 : q11EdgeS004G011082E0AtanP6 = N3.frac (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_856e4c3fee2f229d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64474206365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64474206365 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (64474206365 : Int) * (1787452306752782153896714726660744138663531130207062542301941197683405841315343628524496771775076951249756977059833989895593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (115244568893174159628225974182259384940656681388571835532836898919535168149011908146376305321202618718631875995054307617169787886049445 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanH0) = N3.frac (115244568893174159628225974182259384940656681388571835532836898919535168149011908146376305321202618718631875995054307617169787886049445) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64474206365 : Int) * (5159790392962694535982603687597422719019996696636620804747025267215792811650397949947910620914011739509827560932163198320556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) = N3.frac (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) / (13 : Rat)) = N3.frac (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((115244568893174159628225974182259384940656681388571835532836898919535168149011908146376305321202618718631875995054307617169787886049445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanH0) - ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) / (13 : Rat))) = N3.frac (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((115244568893174159628225974182259384940656681388571835532836898919535168149011908146376305321202618718631875995054307617169787886049445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (332673390596021211259400308204166223428234677580567791181512078698340294725431333659314530373385277813189246109104901814377990269327392578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1811187753769097423725476157153298399797992687710125022171716794132907244743216990537903497026671414035671627175032593531561700179642602854776663882337733980785 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanH0) + ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) / (13 : Rat))) = N3.frac (1811187753769097423725476157153298399797992687710125022171716794132907244743216990537903497026671414035671627175032593531561700179642602854776663882337733980785) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32237103183 : Int) * 1099511627776 - (64474206365 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G011082E0AtanUp - q11EdgeS004G011082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1811187753769097423725476157153298399797992687710125022171716794132907244743216990537903497026671414035671627175032593531561700179642602854776663882337733980785 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanH0) + ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G011082E0AtanUp - q11EdgeS004G011082E0AtanDown)) = N3.frac (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082E0AtanSeries.lo = N3.frac (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cd7d25b15dc5e11
  have hBridge52 : q11EdgeS004G011082E0AtanSeries.hi = N3.frac (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe84171eb16bcea
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanH0) - ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) / (13 : Rat))) = q11EdgeS004G011082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanH0) + ((q11EdgeS004G011082E0AtanDown * q11EdgeS004G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G011082E0AtanUp - q11EdgeS004G011082E0AtanDown)) = q11EdgeS004G011082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b35d167251e2b75 : q11EdgeS004G011082E0AtanShifted.lo = N3.frac (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_178888b1e761fc00 : q11EdgeS004G011082E0AtanShifted.hi = N3.frac (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanShifted_exact : atanS q11EdgeS004G011082E0AtanReduced = q11EdgeS004G011082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082E0AtanReduced q11EdgeS004G011082E0AtanRatio q11EdgeS004G011082E0AtanIndex q11EdgeS004G011082E0AtanSeries q11EdgeS004G011082E0AtanShifted
    q11EdgeS004G011082E0AtanIndex_exact q11EdgeS004G011082E0AtanRatio_exact q11EdgeS004G011082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082E0AtanSeries.lo = N3.frac (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cd7d25b15dc5e11
  have hBridge9 : q11EdgeS004G011082E0AtanSeries.hi = N3.frac (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe84171eb16bcea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1811187753769096962640156791067899594269165516735739350638453667465948667167475914638255007578842962225732529663037544451266592960248688126882150594571620699535 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G011082E0AtanSeries.lo) = N3.frac (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1811187753797221256415272931165815209241199322958614142838985519230997389792481964532930765498335251718170626343211474354034452445307693667671372044662102176369 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G011082E0AtanSeries.hi) = N3.frac (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082E0AtanShifted.lo = N3.frac (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b35d167251e2b75
  have hBridge21 : q11EdgeS004G011082E0AtanShifted.hi = N3.frac (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_178888b1e761fc00
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G011082E0AtanSeries.lo) = q11EdgeS004G011082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G011082E0AtanSeries.hi) = q11EdgeS004G011082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ab898f08232fd2a9 : q11EdgeS004G011082E0AtanPositive.lo = N3.frac (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c8299fd9a12be6c : q11EdgeS004G011082E0AtanPositive.hi = N3.frac (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E0AtanPositive_exact : atanP q11EdgeS004G011082E0AtanMagnitude = q11EdgeS004G011082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082E0AtanMagnitude q11EdgeS004G011082E0AtanReduced q11EdgeS004G011082E0AtanShifted q11EdgeS004G011082E0AtanPositive
    q11EdgeS004G011082E0AtanReduced_exact q11EdgeS004G011082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E0AtanMagnitude = N3.frac (11951717916080513920409) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (11951717916080513920409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8208071384030513920408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082E0AtanShifted.lo = N3.frac (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b35d167251e2b75
  have hBridge24 : q11EdgeS004G011082E0AtanShifted.hi = N3.frac (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_178888b1e761fc00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4475849067905468179903523905498997713880104092458074677144062487784245365982095216531935520121357743562359046907227650560225296445436637490155249907327245193678106194354410533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082E0AtanShifted.hi) = N3.frac (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4475849067892057471553837710975170982248679307548922138989979143141587246275826538248969709126865321045531350830408719939765586346032847688154415709338769050345873041547815899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082E0AtanShifted.lo) = N3.frac (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082E0AtanPositive.lo = N3.frac (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab898f08232fd2a9
  have hBridge46 : q11EdgeS004G011082E0AtanPositive.hi = N3.frac (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c8299fd9a12be6c
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082E0AtanShifted.hi) = q11EdgeS004G011082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082E0AtanShifted.lo) = q11EdgeS004G011082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082E0AtanValue_exact : atanI q11EdgeS004G011082E0AtanArgument = q11EdgeS004G011082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082E0AtanArgument q11EdgeS004G011082E0AtanMagnitude q11EdgeS004G011082E0AtanPositive q11EdgeS004G011082E0AtanValue
    q11EdgeS004G011082E0AtanMagnitude_exact q11EdgeS004G011082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E0AtanArgument = N3.frac (11951717916080513920409) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (11951717916080513920409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11951717916080513920409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082E0AtanPositive.lo = N3.frac (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab898f08232fd2a9
  have hBridge10 : q11EdgeS004G011082E0AtanPositive.hi = N3.frac (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c8299fd9a12be6c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1393351477812 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1326243630359623875679980628748379070430847304925333095783916912864619869282584047331460579168910203854751716342710960202315009793573908731337399744467369672957197164899991552 rfl
  have hInt13 : (18685523910555028750069444722366400743049328721473851880743719838888371788202606436076670427578529607924317779090625443850003919014295457916948522071287698949806813537791601627 : Int) * 1099511627776 < ((1393351477812 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13418744362908547177794432360611541310729016791475652248443569054724414816622272485140229551713125072031417352309883379658704122317366844277380952781876822327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G011082E0AtanPositive.lo) = N3.frac (1393351477812) 1099511627776 := root129_rdn_cert (1393351477812 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1393351477814 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1326485485345543931972586977518514850329991848116674998339803086187936540805616622908959748070124875331479658330657088956603058313885644250712208259644966813317128443444330495 rfl
  have hInt17 : (18685523910568439458492855856856568329948125571329804020803602504013034834630012544197581412002546313103503925821854550849894474456962219418254451929830878858182638453229917221 : Int) * 1099511627776 ≤ (1393351477814 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13418502507922627121501826011841405530829872248284310345887682881401098145099239909562730382811910400554689410321937250904416073797055108758006144266699225186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G011082E0AtanPositive.hi) = N3.frac (1393351477814) 1099511627776 := root129_rup_cert (1393351477814 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082E0AtanValue.lo = N3.frac (348337869453) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G011082E0AtanValue.hi = N3.frac (696675738907) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393351477812 : Int) * 274877906944 = (348337869453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082E0AtanPositive.lo) = q11EdgeS004G011082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1393351477814 : Int) * 549755813888 = (696675738907 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082E0AtanPositive.hi) = q11EdgeS004G011082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082E0 : EV := ⟨⟨((253597577115 : Rat) / 549755813888), ((507195154241 : Rat) / 1099511627776)⟩, ⟨((1795877324129 : Rat) / 2199023255552), ((1795877324137 : Rat) / 2199023255552)⟩, ⟨((348337869453 : Rat) / 274877906944), ((696675738907 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G011082E0AtU_exact : edge q11EdgeS004G011082E0U q11EdgeS004G011082Y = q11EdgeS004G011082E0 := by
  refine q11Edge082_exact q11EdgeS004G011082E0U q11EdgeS004G011082Y q11EdgeS004G011082E0LogArgument q11EdgeS004G011082E0AtanArgument q11EdgeS004G011082E0LogValue q11EdgeS004G011082E0AtanValue q11EdgeS004G011082E0
    q11EdgeS004G011082E0LogArgument_exact q11EdgeS004G011082E0AtanArgument_exact q11EdgeS004G011082E0LogValue_exact q11EdgeS004G011082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E0U = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (11951717916080513920409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11951717916080513920409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082E0LogValue.lo = N3.frac (1795877324129) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082E0LogValue.hi = N3.frac (1795877324137) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1795877324129 : Int) * (2199023255552 : Int) = (1795877324129 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) = N3.frac (1795877324129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1795877324137 : Int) * (2199023255552 : Int) = (1795877324137 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) = N3.frac (1795877324137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082E0AtanValue.lo = N3.frac (348337869453) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G011082E0AtanValue.hi = N3.frac (696675738907) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1795877324129 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-403145931423 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) - (1 : Rat)) = N3.frac (-403145931423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11951717916080513920409 : Int) * (-403145931423 : Int) * (12170496900550460366131466076160000 : Int) = (-4818286451383235333903803594112007 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4818286451383235333903803594112007) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2377050175888761790260051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (348337869453 : Int) * (2377050175888761790260051968 : Int) = (2037584151499076688232265625 : Int) * 1106900244899448841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.lo) = N3.frac (2037584151499076688232265625) (2377050175888761790260051968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2377050175888761790260051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4818286451383235333903803594112007 : Int) * 2377050175888761790260051968 + (2037584151499076688232265625 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (5614144404292037309845396405887993 : Int) * 12170496900550460366131466076160000 * 2377050175888761790260051968 := rfl
  have hBridge57 : ((q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.lo)) = N3.frac (5614144404292037309845396405887993) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1795877324137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-403145931415 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) - (1 : Rat)) = N3.frac (-403145931415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11951717916080513920409 : Int) * (-403145931415 : Int) * (2434099380110092073226293215232000 : Int) = (-963657290257524318115031896549747 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) - (1 : Rat))) = N3.frac (-963657290257524318115031896549747) (2434099380110092073226293215232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (696675738907 : Int) * (4754100351777523580520103936 : Int) = (4075168303004002824170859375 : Int) * 1106900244899448841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.hi) = N3.frac (4075168303004002824170859375) (4754100351777523580520103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2434099380110092073226293215232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-963657290257524318115031896549747 : Int) * 4754100351777523580520103936 + (4075168303004002824170859375 : Int) * 2434099380110092073226293215232000) * (2434099380110092073226293215232000 : Int) = (1122828880880525127860448103450253 : Int) * 2434099380110092073226293215232000 * 4754100351777523580520103936 := rfl
  have hBridge77 : ((q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.hi)) = N3.frac (1122828880880525127860448103450253) (2434099380110092073226293215232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (507195154230 : Int) * 12170496900550460366131466076160000 ≤ (5614144404292037309845396405887993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2232066125884668183903048006893568 rfl
  have hInt80 : (5614144404292037309845396405887993 : Int) * 1099511627776 < ((507195154230 : Int)+1) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9938430774665792182228418069266431 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.lo))) = N3.frac (507195154230) 1099511627776 := root129_rdn_cert (507195154230 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2434099380110092073226293215232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((507195154241 : Int)-1) * 2434099380110092073226293215232000 < (1122828880880525127860448103450253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424050250900660670299960485347327 rfl
  have hInt84 : (1122828880880525127860448103450253 : Int) * 1099511627776 ≤ (507195154241 : Int) * 2434099380110092073226293215232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010049129209431402926332729884672 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.hi))) = N3.frac (507195154241) 1099511627776 := root129_rup_cert (507195154241 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082E0.g.lo = N3.frac (253597577115) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (507195154230 : Int) * 549755813888 = (253597577115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.lo))) = q11EdgeS004G011082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082E0.g.hi = N3.frac (507195154241) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (507195154241 : Int) * 1099511627776 = (507195154241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E0AtanValue.hi))) = q11EdgeS004G011082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082E0.l.lo = N3.frac (1795877324129) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1795877324129 : Int) * 2199023255552 = (1795877324129 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.lo) = q11EdgeS004G011082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082E0.l.hi = N3.frac (1795877324137) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1795877324137 : Int) * 2199023255552 = (1795877324137 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E0LogValue.hi) = q11EdgeS004G011082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082E0.a.lo = N3.frac (348337869453) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (348337869453 : Int) * 274877906944 = (348337869453 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G011082E0AtanValue.lo = q11EdgeS004G011082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082E0.a.hi = N3.frac (696675738907) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (696675738907 : Int) * 549755813888 = (696675738907 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G011082E0AtanValue.hi = q11EdgeS004G011082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082E0_exact : edge (q11EdgeS004G011082X) q11EdgeS004G011082Y = q11EdgeS004G011082E0 := by
  rw [q11EdgeS004G011082E0U_exact]
  exact q11EdgeS004G011082E0AtU_exact

end Li2Lean.P0.Q11Data
end
