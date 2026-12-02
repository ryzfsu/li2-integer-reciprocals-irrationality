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
def q11EdgeS004G011082P04U : Rat := ((7800841997707580766659 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082P04LogArgument : Rat := ((74868025230128391208349139697391738206022281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082P04AtanArgument : Rat := ((7800841997707580766659 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082P04U_exact : q11EdgeS004G011082X - pinnedEdge 4 = q11EdgeS004G011082P04U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (24 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (7800841997707580766659 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 4) = N3.frac (7800841997707580766659) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P04U = N3.frac (7800841997707580766659) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7800841997707580766659 : Int) * 5534501224497244205000 = (7800841997707580766659 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 4) = q11EdgeS004G011082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P04LogArgument_exact : q11EdgeS004G011082P04U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P04LogArgument := by
  have hBridge1 : q11EdgeS004G011082P04U = N3.frac (7800841997707580766659) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7800841997707580766659 : Int) * (7800841997707580766659 : Int) * (30630703803961495498646065639406082025000000 : Int) = (60853135873198399531146639697391738206022281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082P04U * q11EdgeS004G011082P04U) = N3.frac (60853135873198399531146639697391738206022281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04U ^ 2) = (q11EdgeS004G011082P04U * q11EdgeS004G011082P04U) := pow_two q11EdgeS004G011082P04U
  have hBridge8 : (q11EdgeS004G011082P04U ^ 2) = N3.frac (60853135873198399531146639697391738206022281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60853135873198399531146639697391738206022281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (74868025230128391208349139697391738206022281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P04U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (74868025230128391208349139697391738206022281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P04LogArgument = N3.frac (74868025230128391208349139697391738206022281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74868025230128391208349139697391738206022281 : Int) * 30630703803961495498646065639406082025000000 = (74868025230128391208349139697391738206022281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P04U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P04AtanArgument_exact : q11EdgeS004G011082P04U / q11EdgeS004G011082Y = q11EdgeS004G011082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P04U = N3.frac (7800841997707580766659) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7800841997707580766659 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (7800841997707580766659 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P04U / q11EdgeS004G011082Y) = N3.frac (7800841997707580766659) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P04AtanArgument = N3.frac (7800841997707580766659) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7800841997707580766659 : Int) * 3743646532050000000000 = (7800841997707580766659 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P04U / q11EdgeS004G011082Y) = q11EdgeS004G011082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P04LogK : Int := 1
def q11EdgeS004G011082P04LogDown : Rat := ((1343721398241 : Rat) / 1099511627776)
def q11EdgeS004G011082P04LogUp : Rat := ((671860699121 : Rat) / 549755813888)
def q11EdgeS004G011082P04LogY : Rat := ((244209770465 : Rat) / 2443233026017)
theorem q11EdgeS004G011082P04LogK_exact : logRed q11EdgeS004G011082P04LogArgument = q11EdgeS004G011082P04LogK := by
  have hBridge1 : q11EdgeS004G011082P04LogArgument = N3.frac (74868025230128391208349139697391738206022281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11224276141686583268411850580349628011215879 : Int) * 74868025230128391208349139697391738206022281 + (27434543938132999965554440351429261631269319 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P04LogArgument.num = (74868025230128391208349139697391738206022281 : Int) ∧ q11EdgeS004G011082P04LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (-11224276141686583268411850580349628011215879) (27434543938132999965554440351429261631269319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74868025230128391208349139697391738206022281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74868025230128391208349139697391738206022281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74868025230128391208349139697391738206022281 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61261407607922990997292131278812164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74868025230128391208349139697391738206022281 : Int) * 1 * (61261407607922990997292131278812164050000000 : Int) = (74868025230128391208349139697391738206022281 : Int) * 30630703803961495498646065639406082025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P04LogArgument / pow2z (1 : Int)) = N3.frac (74868025230128391208349139697391738206022281) (61261407607922990997292131278812164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (61261407607922990997292131278812164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61261407607922990997292131278812164049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (74868025230128391208349139697391738206022281 : Int) * 3 ≤ (4 : Int) * 61261407607922990997292131278812164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20441554741306790364121106023073441581933157 rfl
  have hBridge42 : (q11EdgeS004G011082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (61261407607922990997292131278812164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61261407607922990997292131278812164049999999 rfl
  have hInt45 : (2 : Int) * 61261407607922990997292131278812164050000000 ≤ (74868025230128391208349139697391738206022281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102081260474539191630463156534550886518066843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74868025230128391208349139697391738206022281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G011082P04LogDown_exact : rdn (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK) = q11EdgeS004G011082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogArgument = N3.frac (74868025230128391208349139697391738206022281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61261407607922990997292131278812164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74868025230128391208349139697391738206022281 : Int) * 1 * (61261407607922990997292131278812164050000000 : Int) = (74868025230128391208349139697391738206022281 : Int) * 30630703803961495498646065639406082025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK) = N3.frac (74868025230128391208349139697391738206022281) (61261407607922990997292131278812164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61261407607922990997292131278812164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1343721398241 : Int) * 61261407607922990997292131278812164050000000 ≤ (74868025230128391208349139697391738206022281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22987842231852463695997641572534792384477056 rfl
  have hInt18 : (74868025230128391208349139697391738206022281 : Int) * 1099511627776 < ((1343721398241 : Int)+1) * 61261407607922990997292131278812164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38273565376070527301294489706277371665522943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK)) = N3.frac (1343721398241) 1099511627776 := root129_rdn_cert (1343721398241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P04LogDown = N3.frac (1343721398241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343721398241 : Int) * 1099511627776 = (1343721398241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK)) = q11EdgeS004G011082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P04LogUp_exact : rup (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK) = q11EdgeS004G011082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogArgument = N3.frac (74868025230128391208349139697391738206022281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61261407607922990997292131278812164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74868025230128391208349139697391738206022281 : Int) * 1 * (61261407607922990997292131278812164050000000 : Int) = (74868025230128391208349139697391738206022281 : Int) * 30630703803961495498646065639406082025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK) = N3.frac (74868025230128391208349139697391738206022281) (61261407607922990997292131278812164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61261407607922990997292131278812164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1343721398242 : Int)-1) * 61261407607922990997292131278812164050000000 < (74868025230128391208349139697391738206022281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22987842231852463695997641572534792384477055 rfl
  have hInt18 : (74868025230128391208349139697391738206022281 : Int) * 1099511627776 ≤ (1343721398242 : Int) * 61261407607922990997292131278812164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38273565376070527301294489706277371665522944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK)) = N3.frac (1343721398242) 1099511627776 := root129_rup_cert (1343721398242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P04LogUp = N3.frac (671860699121) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343721398242 : Int) * 549755813888 = (671860699121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P04LogArgument / pow2z q11EdgeS004G011082P04LogK)) = q11EdgeS004G011082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P04LogY_exact : logCoordinate q11EdgeS004G011082P04LogDown = q11EdgeS004G011082P04LogY := by
  have hBridge1 : q11EdgeS004G011082P04LogDown = N3.frac (1343721398241) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1343721398241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (244209770465 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P04LogDown - (1 : Rat)) = N3.frac (244209770465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1343721398241 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2443233026017 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P04LogDown + (1 : Rat)) = N3.frac (2443233026017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244209770465 : Int) * 1099511627776 * (2443233026017 : Int) = (244209770465 : Int) * 1099511627776 * (2443233026017 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P04LogDown - (1 : Rat)) / (q11EdgeS004G011082P04LogDown + (1 : Rat))) = N3.frac (244209770465) (2443233026017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P04LogDown = ((q11EdgeS004G011082P04LogDown - (1 : Rat)) / (q11EdgeS004G011082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P04LogDown = N3.frac (244209770465) (2443233026017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt23 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244209770465 : Int) * 2443233026017 = (244209770465 : Int) * 2443233026017 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P04LogDown = q11EdgeS004G011082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P04LogH0 : Rat := ((752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876 : Rat) / 750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451)
def q11EdgeS004G011082P04LogH1 : Rat := ((42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273 : Rat) / 125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659)
def q11EdgeS004G011082P04LogH2 : Rat := ((21209813906839453197236134315257109073658607397249703515891510158750883671456 : Rat) / 105291797653933001451303153153122836636071884111225649193948136168821175636655)
def q11EdgeS004G011082P04LogH3 : Rat := ((507908815804169706864019477620432139356094161508697 : Rat) / 3527725266537813249804298727113455109412061492516579)
def q11EdgeS004G011082P04LogH4 : Rat := ((66200009521537164464573204 : Rat) / 590969374322598473289544611)
def q11EdgeS004G011082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P04LogP1 : Rat := ((59638411990567986316225 : Rat) / 5969387619420186598884289)
def q11EdgeS004G011082P04LogP2 : Rat := ((3556740184756723363963740551530918845698250625 : Rat) / 35633588550887002523275744718317728377899611035521)
def q11EdgeS004G011082P04LogP3 : Rat := ((212118336481930365657837675634969918253343206375382572310420553890625 : Rat) / 212710702331177780709703339703278457850650270931768988270602295290547829569)
def q11EdgeS004G011082P04LogP4 : Rat := ((12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625 : Rat) / 1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441)
def q11EdgeS004G011082P04LogP5 : Rat := ((754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625 : Rat) / 7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449)
def q11EdgeS004G011082P04LogP6 : Rat := ((44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625 : Rat) / 45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761)
theorem q11EdgeS004G011082P04LogH6_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 6 0 = q11EdgeS004G011082P04LogH6 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P04LogH5_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 5 1 = q11EdgeS004G011082P04LogH5 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59638411990567986316225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5969387619420186598884289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH6)) = q11EdgeS004G011082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 5 0 q11EdgeS004G011082P04LogH6 q11EdgeS004G011082P04LogH5 q11EdgeS004G011082P04LogH6_exact hBridge32
theorem q11EdgeS004G011082P04LogH4_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 4 2 = q11EdgeS004G011082P04LogH4 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH4 = N3.frac (66200009521537164464573204) (590969374322598473289544611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65663263813622052587727179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59638411990567986316225 : Int) * (1 : Int) * (65663263813622052587727179 : Int) = (59638411990567986316225 : Int) * 5969387619420186598884289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH5) = N3.frac (59638411990567986316225) (65663263813622052587727179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65663263813622052587727179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (590969374322598473289544611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65663263813622052587727179 + (59638411990567986316225 : Int) * 9) * (590969374322598473289544611 : Int) = (66200009521537164464573204 : Int) * 9 * 65663263813622052587727179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH5)) = N3.frac (66200009521537164464573204) (590969374322598473289544611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (590969374322598473289544611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (590969374322598473289544611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66200009521537164464573204 : Int) * 590969374322598473289544611 = (66200009521537164464573204 : Int) * 590969374322598473289544611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH5)) = q11EdgeS004G011082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 4 1 q11EdgeS004G011082P04LogH5 q11EdgeS004G011082P04LogH4 q11EdgeS004G011082P04LogH5_exact hBridge32
theorem q11EdgeS004G011082P04LogH3_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 3 3 = q11EdgeS004G011082P04LogH3 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH3 = N3.frac (507908815804169706864019477620432139356094161508697) (3527725266537813249804298727113455109412061492516579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P04LogH4 = N3.frac (66200009521537164464573204) (590969374322598473289544611) := rfl
  have hInt19 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (590969374322598473289544611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3527725266537813249804298727113455109412061492516579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59638411990567986316225 : Int) * (66200009521537164464573204 : Int) * (3527725266537813249804298727113455109412061492516579 : Int) = (3948063441624956891976802318509980868656805434900 : Int) * 5969387619420186598884289 * 590969374322598473289544611 := rfl
  have hBridge23 : ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH4) = N3.frac (3948063441624956891976802318509980868656805434900) (3527725266537813249804298727113455109412061492516579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3527725266537813249804298727113455109412061492516579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3527725266537813249804298727113455109412061492516579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3527725266537813249804298727113455109412061492516579 + (3948063441624956891976802318509980868656805434900 : Int) * 7) * (3527725266537813249804298727113455109412061492516579 : Int) = (507908815804169706864019477620432139356094161508697 : Int) * 7 * 3527725266537813249804298727113455109412061492516579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH4)) = N3.frac (507908815804169706864019477620432139356094161508697) (3527725266537813249804298727113455109412061492516579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3527725266537813249804298727113455109412061492516579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3527725266537813249804298727113455109412061492516579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507908815804169706864019477620432139356094161508697 : Int) * 3527725266537813249804298727113455109412061492516579 = (507908815804169706864019477620432139356094161508697 : Int) * 3527725266537813249804298727113455109412061492516579 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH4)) = q11EdgeS004G011082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 3 2 q11EdgeS004G011082P04LogH4 q11EdgeS004G011082P04LogH3 q11EdgeS004G011082P04LogH4_exact hBridge32
theorem q11EdgeS004G011082P04LogH2_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 2 4 = q11EdgeS004G011082P04LogH2 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH2 = N3.frac (21209813906839453197236134315257109073658607397249703515891510158750883671456) (105291797653933001451303153153122836636071884111225649193948136168821175636655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P04LogH3 = N3.frac (507908815804169706864019477620432139356094161508697) (3527725266537813249804298727113455109412061492516579) := rfl
  have hInt19 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3527725266537813249804298727113455109412061492516579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21058359530786600290260630630624567327214376822245129838789627233764235127331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59638411990567986316225 : Int) * (507908815804169706864019477620432139356094161508697 : Int) * (21058359530786600290260630630624567327214376822245129838789627233764235127331 : Int) = (30290875210570581395100736926508349288846115000914735420376584997329708825 : Int) * 5969387619420186598884289 * 3527725266537813249804298727113455109412061492516579 := rfl
  have hBridge23 : ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH3) = N3.frac (30290875210570581395100736926508349288846115000914735420376584997329708825) (21058359530786600290260630630624567327214376822245129838789627233764235127331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21058359530786600290260630630624567327214376822245129838789627233764235127331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105291797653933001451303153153122836636071884111225649193948136168821175636655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21058359530786600290260630630624567327214376822245129838789627233764235127331 + (30290875210570581395100736926508349288846115000914735420376584997329708825 : Int) * 5) * (105291797653933001451303153153122836636071884111225649193948136168821175636655 : Int) = (21209813906839453197236134315257109073658607397249703515891510158750883671456 : Int) * 5 * 21058359530786600290260630630624567327214376822245129838789627233764235127331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH3)) = N3.frac (21209813906839453197236134315257109073658607397249703515891510158750883671456) (105291797653933001451303153153122836636071884111225649193948136168821175636655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105291797653933001451303153153122836636071884111225649193948136168821175636655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105291797653933001451303153153122836636071884111225649193948136168821175636655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21209813906839453197236134315257109073658607397249703515891510158750883671456 : Int) * 105291797653933001451303153153122836636071884111225649193948136168821175636655 = (21209813906839453197236134315257109073658607397249703515891510158750883671456 : Int) * 105291797653933001451303153153122836636071884111225649193948136168821175636655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH3)) = q11EdgeS004G011082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 2 3 q11EdgeS004G011082P04LogH3 q11EdgeS004G011082P04LogH2 q11EdgeS004G011082P04LogH3_exact hBridge32
theorem q11EdgeS004G011082P04LogH1_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 1 5 = q11EdgeS004G011082P04LogH1 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH1 = N3.frac (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273) (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P04LogH2 = N3.frac (21209813906839453197236134315257109073658607397249703515891510158750883671456) (105291797653933001451303153153122836636071884111225649193948136168821175636655) := rfl
  have hInt19 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105291797653933001451303153153122836636071884111225649193948136168821175636655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59638411990567986316225 : Int) * (21209813906839453197236134315257109073658607397249703515891510158750883671456 : Int) * (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) = (252983924003873934526370964792454292798480296552665957156983357857464030755335562104290759324434720 : Int) * 5969387619420186598884289 * 105291797653933001451303153153122836636071884111225649193948136168821175636655 := rfl
  have hBridge23 : ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH2) = N3.frac (252983924003873934526370964792454292798480296552665957156983357857464030755335562104290759324434720) (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 + (252983924003873934526370964792454292798480296552665957156983357857464030755335562104290759324434720 : Int) * 3) * (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) = (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273 : Int) * 3 * 125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH2)) = N3.frac (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273) (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273 : Int) * 125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 = (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273 : Int) * 125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH2)) = q11EdgeS004G011082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 1 4 q11EdgeS004G011082P04LogH2 q11EdgeS004G011082P04LogH1 q11EdgeS004G011082P04LogH2_exact hBridge32
theorem q11EdgeS004G011082P04LogH0_exact : hsum (q11EdgeS004G011082P04LogY ^ 2) 0 6 = q11EdgeS004G011082P04LogH0 := by
  have hBridge1 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt2 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge6 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge8 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P04LogH0 = N3.frac (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876) (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P04LogH1 = N3.frac (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273) (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659) := rfl
  have hInt19 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59638411990567986316225 : Int) * (42154820813462747792228833731676665406930626003779056515011174241075153850472517323448441234807902273 : Int) * (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) = (2514046571061861652735369770451716391961392724239257086223749688081682889159014731027135235474925981215508383927561074279425 : Int) * 5969387619420186598884289 * 125705510668376621573107388300652633342396437121679171673562572649653069459151545284032451426450402659 := rfl
  have hBridge23 : ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH1) = N3.frac (2514046571061861652735369770451716391961392724239257086223749688081682889159014731027135235474925981215508383927561074279425) (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 + (2514046571061861652735369770451716391961392724239257086223749688081682889159014731027135235474925981215508383927561074279425 : Int) * 1) * (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) = (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876 : Int) * 1 * 750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH1)) = N3.frac (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876) (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876 : Int) * 750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 = (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876 : Int) * 750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P04LogY ^ 2) * q11EdgeS004G011082P04LogH1)) = q11EdgeS004G011082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 0 5 q11EdgeS004G011082P04LogH1 q11EdgeS004G011082P04LogH0 q11EdgeS004G011082P04LogH1_exact hBridge32
theorem q11EdgeS004G011082P04LogP0_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P04LogP0 := by
  have hBridge1 : q11EdgeS004G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P04LogP1_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P04LogP1 := by
  have hBridge1 : q11EdgeS004G011082P04LogP1 = N3.frac (59638411990567986316225) (5969387619420186598884289) := rfl
  have hBridge2 : q11EdgeS004G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt4 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge8 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge10 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (59638411990567986316225 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 1 * 5969387619420186598884289 := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogP0 * (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59638411990567986316225 : Int) * 5969387619420186598884289 = (59638411990567986316225 : Int) * 5969387619420186598884289 := rfl
  have hBridge19 : (q11EdgeS004G011082P04LogP0 * (q11EdgeS004G011082P04LogY ^ 2)) = q11EdgeS004G011082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 0 q11EdgeS004G011082P04LogP0 q11EdgeS004G011082P04LogP1 q11EdgeS004G011082P04LogP0_exact hBridge19
theorem q11EdgeS004G011082P04LogP2_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P04LogP2 := by
  have hBridge1 : q11EdgeS004G011082P04LogP2 = N3.frac (3556740184756723363963740551530918845698250625) (35633588550887002523275744718317728377899611035521) := rfl
  have hBridge2 : q11EdgeS004G011082P04LogP1 = N3.frac (59638411990567986316225) (5969387619420186598884289) := rfl
  have hBridge3 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt4 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge8 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge10 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge9.trans hBridge8
  have hInt11 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35633588550887002523275744718317728377899611035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59638411990567986316225 : Int) * (59638411990567986316225 : Int) * (35633588550887002523275744718317728377899611035521 : Int) = (3556740184756723363963740551530918845698250625 : Int) * 5969387619420186598884289 * 5969387619420186598884289 := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogP1 * (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (3556740184756723363963740551530918845698250625) (35633588550887002523275744718317728377899611035521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35633588550887002523275744718317728377899611035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35633588550887002523275744718317728377899611035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3556740184756723363963740551530918845698250625 : Int) * 35633588550887002523275744718317728377899611035521 = (3556740184756723363963740551530918845698250625 : Int) * 35633588550887002523275744718317728377899611035521 := rfl
  have hBridge19 : (q11EdgeS004G011082P04LogP1 * (q11EdgeS004G011082P04LogY ^ 2)) = q11EdgeS004G011082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 1 q11EdgeS004G011082P04LogP1 q11EdgeS004G011082P04LogP2 q11EdgeS004G011082P04LogP1_exact hBridge19
theorem q11EdgeS004G011082P04LogP3_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P04LogP3 := by
  have hBridge1 : q11EdgeS004G011082P04LogP3 = N3.frac (212118336481930365657837675634969918253343206375382572310420553890625) (212710702331177780709703339703278457850650270931768988270602295290547829569) := rfl
  have hBridge2 : q11EdgeS004G011082P04LogP2 = N3.frac (3556740184756723363963740551530918845698250625) (35633588550887002523275744718317728377899611035521) := rfl
  have hBridge3 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt4 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge8 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge10 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge9.trans hBridge8
  have hInt11 : (35633588550887002523275744718317728377899611035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212710702331177780709703339703278457850650270931768988270602295290547829569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3556740184756723363963740551530918845698250625 : Int) * (59638411990567986316225 : Int) * (212710702331177780709703339703278457850650270931768988270602295290547829569 : Int) = (212118336481930365657837675634969918253343206375382572310420553890625 : Int) * 35633588550887002523275744718317728377899611035521 * 5969387619420186598884289 := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogP2 * (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (212118336481930365657837675634969918253343206375382572310420553890625) (212710702331177780709703339703278457850650270931768988270602295290547829569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212710702331177780709703339703278457850650270931768988270602295290547829569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (212710702331177780709703339703278457850650270931768988270602295290547829569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212118336481930365657837675634969918253343206375382572310420553890625 : Int) * 212710702331177780709703339703278457850650270931768988270602295290547829569 = (212118336481930365657837675634969918253343206375382572310420553890625 : Int) * 212710702331177780709703339703278457850650270931768988270602295290547829569 := rfl
  have hBridge19 : (q11EdgeS004G011082P04LogP2 * (q11EdgeS004G011082P04LogY ^ 2)) = q11EdgeS004G011082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 2 q11EdgeS004G011082P04LogP2 q11EdgeS004G011082P04LogP3 q11EdgeS004G011082P04LogP2_exact hBridge19
theorem q11EdgeS004G011082P04LogP4_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P04LogP4 := by
  have hBridge1 : q11EdgeS004G011082P04LogP4 = N3.frac (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625) (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441) := rfl
  have hBridge2 : q11EdgeS004G011082P04LogP3 = N3.frac (212118336481930365657837675634969918253343206375382572310420553890625) (212710702331177780709703339703278457850650270931768988270602295290547829569) := rfl
  have hBridge3 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt4 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge8 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge10 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge9.trans hBridge8
  have hInt11 : (212710702331177780709703339703278457850650270931768988270602295290547829569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212118336481930365657837675634969918253343206375382572310420553890625 : Int) * (59638411990567986316225 : Int) * (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 : Int) = (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625 : Int) * 212710702331177780709703339703278457850650270931768988270602295290547829569 * 5969387619420186598884289 := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogP3 * (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625) (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625 : Int) * 1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 = (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625 : Int) * 1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 := rfl
  have hBridge19 : (q11EdgeS004G011082P04LogP3 * (q11EdgeS004G011082P04LogY ^ 2)) = q11EdgeS004G011082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 3 q11EdgeS004G011082P04LogP3 q11EdgeS004G011082P04LogP4 q11EdgeS004G011082P04LogP3_exact hBridge19
theorem q11EdgeS004G011082P04LogP5_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P04LogP5 := by
  have hBridge1 : q11EdgeS004G011082P04LogP5 = N3.frac (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625) (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449) := rfl
  have hBridge2 : q11EdgeS004G011082P04LogP4 = N3.frac (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625) (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441) := rfl
  have hBridge3 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt4 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge8 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge10 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge9.trans hBridge8
  have hInt11 : (1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12650400741863290650135617326729283306232426338340066235394610644864751606178610185312890625 : Int) * (59638411990567986316225 : Int) * (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 : Int) = (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625 : Int) * 1269752633013905268415226144451036700428246839612920925995581541915687570294460053374065165923741441 * 5969387619420186598884289 := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogP4 * (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625) (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625 : Int) * 7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 = (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625 : Int) * 7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 := rfl
  have hBridge19 : (q11EdgeS004G011082P04LogP4 * (q11EdgeS004G011082P04LogY ^ 2)) = q11EdgeS004G011082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 4 q11EdgeS004G011082P04LogP4 q11EdgeS004G011082P04LogP5 q11EdgeS004G011082P04LogP4_exact hBridge19
theorem q11EdgeS004G011082P04LogP6_exact : (q11EdgeS004G011082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P04LogP6 := by
  have hBridge1 : q11EdgeS004G011082P04LogP6 = N3.frac (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625) (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761) := rfl
  have hBridge2 : q11EdgeS004G011082P04LogP5 = N3.frac (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625) (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449) := rfl
  have hBridge3 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hInt4 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge8 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge10 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge9.trans hBridge8
  have hInt11 : (7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (754449811289029822566043833103390451596594024516193347289909549566447922727689085735443458900104727095100087890625 : Int) * (59638411990567986316225 : Int) * (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 : Int) = (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625 : Int) * 7579645647239389804407206325296028032190158283037801903490238555307998327844795996013220251086627505700520134034947113120449 * 5969387619420186598884289 := rfl
  have hBridge15 : (q11EdgeS004G011082P04LogP5 * (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625) (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625 : Int) * 45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 = (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625 : Int) * 45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 := rfl
  have hBridge19 : (q11EdgeS004G011082P04LogP5 * (q11EdgeS004G011082P04LogY ^ 2)) = q11EdgeS004G011082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04LogY ^ 2) 5 q11EdgeS004G011082P04LogP5 q11EdgeS004G011082P04LogP6 q11EdgeS004G011082P04LogP5_exact hBridge19
def q11EdgeS004G011082P04LogPositive : QI := ⟨((491329965961 : Rat) / 549755813888), ((245664982981 : Rat) / 274877906944)⟩
theorem q11EdgeS004G011082P04LogPositive_exact : logPos q11EdgeS004G011082P04LogArgument q11EdgeS004G011082P04LogK = q11EdgeS004G011082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P04LogArgument q11EdgeS004G011082P04LogK q11EdgeS004G011082P04LogDown q11EdgeS004G011082P04LogUp q11EdgeS004G011082P04LogY q11EdgeS004G011082P04LogH0 q11EdgeS004G011082P04LogP6 q11EdgeS004G011082P04LogPositive
    q11EdgeS004G011082P04LogDown_exact q11EdgeS004G011082P04LogUp_exact q11EdgeS004G011082P04LogY_exact q11EdgeS004G011082P04LogH0_exact q11EdgeS004G011082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P04LogDown = N3.frac (1343721398241) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P04LogUp = N3.frac (671860699121) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082P04LogY = N3.frac (244209770465) (2443233026017) := rfl
  have hBridge7 : q11EdgeS004G011082P04LogH0 = N3.frac (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876) (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451) := rfl
  have hBridge8 : q11EdgeS004G011082P04LogP6 = N3.frac (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625) (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1343721398241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343721398240 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2443233026017 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2443233026016 rfl
  have hInt15 : (0 : Int) * 2443233026017 ≤ (244209770465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244209770465 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G011082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244209770465 : Int) * (752898965647761452289048795974758491578787062744981645531757366663573517345793818336335940093051049045567001653387325273203876 : Int) * (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) = (183865283584175744304583655298180387162265224056063520485948459380984131547669004409132508099253987428945374799551994194709411973108322340 : Int) * 2443233026017 * 750384919076699590636313426204306775186825670020742388445533616975491834456634803605308804857576123064351493269459764198924451 := rfl
  have hBridge21 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0) = N3.frac (183865283584175744304583655298180387162265224056063520485948459380984131547669004409132508099253987428945374799551994194709411973108322340) (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (183865283584175744304583655298180387162265224056063520485948459380984131547669004409132508099253987428945374799551994194709411973108322340 : Int) * (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) = (367730567168351488609167310596360774324530448112127040971896918761968263095338008818265016198507974857890749599103988389418823946216644680 : Int) * 1 * 1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) = N3.frac (367730567168351488609167310596360774324530448112127040971896918761968263095338008818265016198507974857890749599103988389418823946216644680) (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (110546137629596179221852736120971423624187878012876928579141876706653698331963258324535843316109004736132269306807745330152605126271824625671260366600027585123937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (244209770465 : Int) * (44994188671861430694681023570692252631686101167029087881914575684066194908685302077205212724849090693781537626115758652762419824462890625 : Int) * (110546137629596179221852736120971423624187878012876928579141876706653698331963258324535843316109004736132269306807745330152605126271824625671260366600027585123937 : Int) = (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * 2443233026017 * 45245842886222920552804833635862018448492527744364468822257840884586714422108210393583638362056948915840867147495103722720056405698562977256670725761 := rfl
  have hBridge31 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) = N3.frac (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625) (110546137629596179221852736120971423624187878012876928579141876706653698331963258324535843316109004736132269306807745330152605126271824625671260366600027585123937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2443233026017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (244209770465 : Int) * (244209770465 : Int) * (5969387619420186598884289 : Int) = (59638411990567986316225 : Int) * 2443233026017 * 2443233026017 := rfl
  have hBridge36 : (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) = N3.frac (59638411990567986316225) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G011082P04LogY ^ 2) = (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogY) := pow_two q11EdgeS004G011082P04LogY
  have hBridge38 : (q11EdgeS004G011082P04LogY ^ 2) = N3.frac (59638411990567986316225) (5969387619420186598884289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5969387619420186598884289 - (59638411990567986316225 : Int) * 1) * (5969387619420186598884289 : Int) = (5909749207429618612568064 : Int) * 1 * 5969387619420186598884289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2)) = N3.frac (5909749207429618612568064) (5969387619420186598884289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (110546137629596179221852736120971423624187878012876928579141876706653698331963258324535843316109004736132269306807745330152605126271824625671260366600027585123937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5969387619420186598884289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109441703386044701922693847384338000249470604111883224429384533663400685764351534494853569246286120280645210187582225926513067476539306074156748195698246273728512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5909749207429618612568064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * 5969387619420186598884289 * (109441703386044701922693847384338000249470604111883224429384533663400685764351534494853569246286120280645210187582225926513067476539306074156748195698246273728512 : Int) = (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * 110546137629596179221852736120971423624187878012876928579141876706653698331963258324535843316109004736132269306807745330152605126271824625671260366600027585123937 * (5909749207429618612568064 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))) = N3.frac (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625) (109441703386044701922693847384338000249470604111883224429384533663400685764351534494853569246286120280645210187582225926513067476539306074156748195698246273728512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (109441703386044701922693847384338000249470604111883224429384533663400685764351534494853569246286120280645210187582225926513067476539306074156748195698246273728512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * (54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 : Int) = (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * 1 * 109441703386044701922693847384338000249470604111883224429384533663400685764351534494853569246286120280645210187582225926513067476539306074156748195698246273728512 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2)))) = N3.frac (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625) (54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G011082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G011082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G011082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((671860699121 : Int) * 1099511627776 - (1343721398241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G011082P04LogUp - q11EdgeS004G011082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1343721398241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1343721398241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1343721398241 : Int) = (1 : Int) * 1099511627776 * (1343721398241 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G011082P04LogUp - q11EdgeS004G011082P04LogDown) / q11EdgeS004G011082P04LogDown) = N3.frac (1) (1343721398241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((367730567168351488609167310596360774324530448112127040971896918761968263095338008818265016198507974857890749599103988389418823946216644680 : Int) * 54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 - (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * 1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667) * (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) = (362199237978105618885740545371172338515627730282887271293667017095749548711281788339616533191463869758677383497728205324581987270269366083064758596472824904359295 : Int) * 1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 * 54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) = N3.frac (362199237978105618885740545371172338515627730282887271293667017095749548711281788339616533191463869758677383497728205324581987270269366083064758596472824904359295) (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G011082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((362199237978105618885740545371172338515627730282887271293667017095749548711281788339616533191463869758677383497728205324581987270269366083064758596472824904359295 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448) * (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 : Int) = (769556127667616963711180740218273294100820029460571983408175235013077713125260129619453528141137264197630171770612890031380397460138148062404595323277473379190782586243196652683 : Int) * 1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogK : Rat) * L2.lo)) = N3.frac (769556127667616963711180740218273294100820029460571983408175235013077713125260129619453528141137264197630171770612890031380397460138148062404595323277473379190782586243196652683) (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((367730567168351488609167310596360774324530448112127040971896918761968263095338008818265016198507974857890749599103988389418823946216644680 : Int) * 54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 + (10988020487814183194234558262590009716337854951930942177620671552543675816515989255193472708236893640092356906528490410110448183510048111441650390625 : Int) * 1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667) * (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) = (362199237978830828237936281461991819360958670924165569720494459279472513033749670943506588482306638957421018477974300880412867637336655663176421771827973830140545 : Int) * 1833365216513286410547625210830393464817483012277431944878601155791329954026358278175277132617909459862442685720454788454565468353500441667 * 54720851693022350961346923692169000124735302055941612214692266831700342882175767247426784623143060140322605093791112963256533738269653037078374097849123136864256 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) = N3.frac (362199237978830828237936281461991819360958670924165569720494459279472513033749670943506588482306638957421018477974300880412867637336655663176421771827973830140545) (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1343721398241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((362199237978830828237936281461991819360958670924165569720494459279472513033749670943506588482306638957421018477974300880412867637336655663176421771827973830140545 : Int) * 1343721398241 + (1 : Int) * 1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448) * (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) = (362199237980174699153613896272920165768379538326269585276209383939887534542759004388266207439403886674170770114283329743362202594505117669528499828631185900102273 : Int) * 1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 * 1343721398241 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogUp - q11EdgeS004G011082P04LogDown) / q11EdgeS004G011082P04LogDown)) = N3.frac (362199237980174699153613896272920165768379538326269585276209383939887534542759004388266207439403886674170770114283329743362202594505117669528499828631185900102273) (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G011082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((362199237980174699153613896272920165768379538326269585276209383939887534542759004388266207439403886674170770114283329743362202594505117669528499828631185900102273 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448) * (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 : Int) = (769556127668603578067068696364331169178294745897541688506641455779137616763414188483139033799788528977035036324597935179948961537673232936677517288648252200166355336920792298357 : Int) * 1805788105869737581724448481841577004116264967846073203084844805446111315111800319165083892563720984630645968095106727787465613362898550223586345229021063516520448 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogUp - q11EdgeS004G011082P04LogDown) / q11EdgeS004G011082P04LogDown)) + ((q11EdgeS004G011082P04LogK : Rat) * L2.hi)) = N3.frac (769556127668603578067068696364331169178294745897541688506641455779137616763414188483139033799788528977035036324597935179948961537673232936677517288648252200166355336920792298357) (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (982659931922 : Int) * 861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 ≤ (769556127667616963711180740218273294100820029460571983408175235013077713125260129619453528141137264197630171770612890031380397460138148062404595323277473379190782586243196652683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201168543334464948650882798812542846088721704868716004942695481618102999062846491315165359573834601581203181882019388173162073702029847922902003447786154127572256197159847723008 rfl
  have hInt114 : (769556127667616963711180740218273294100820029460571983408175235013077713125260129619453528141137264197630171770612890031380397460138148062404595323277473379190782586243196652683 : Int) * 1099511627776 < ((982659931922 : Int)+1) * 861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659898325385464547029186400673987936666302712935083244269972367658492743692948186021090616418235112312041546251709939881011211478490472122371941992993085296427743802840152276991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogK : Rat) * L2.lo))) = N3.frac (982659931922) 1099511627776 := root129_rdn_cert (982659931922 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((982659931924 : Int)-1) * 861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 < (769556127668603578067068696364331169178294745897541688506641455779137616763414188483139033799788528977035036324597935179948961537673232936677517288648252200166355336920792298357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424895631044071884996611431263899644430280644678197511171525975453981017379223035260220537906385073972859672611763705352549832383646262502278182842725002135005251546109320364031 rfl
  have hInt118 : (769556127668603578067068696364331169178294745897541688506641455779137616763414188483139033799788528977035036324597935179948961537673232936677517288648252200166355336920792298357 : Int) * 1099511627776 ≤ (982659931924 : Int) * 861066868719929495680069199486530782755024417803799249212667849276595742755794677336255975992069713893244728133729328054173285180520320045273945440779239424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436171237675857610683457768222631138324743773125601738041141873822614725376571642076035438085684639920385055521965622701623452796874057542995762598054237288994748453890679635968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogUp - q11EdgeS004G011082P04LogDown) / q11EdgeS004G011082P04LogDown)) + ((q11EdgeS004G011082P04LogK : Rat) * L2.hi))) = N3.frac (982659931924) 1099511627776 := root129_rup_cert (982659931924 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G011082P04LogPositive.lo = N3.frac (491329965961) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G011082P04LogPositive.hi = N3.frac (245664982981) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (982659931922 : Int) * 549755813888 = (491329965961 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogK : Rat) * L2.lo))) = q11EdgeS004G011082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (982659931924 : Int) * 274877906944 = (245664982981 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P04LogY * q11EdgeS004G011082P04LogP6) / ((1 : Rat) - (q11EdgeS004G011082P04LogY ^ 2))))) + ((q11EdgeS004G011082P04LogUp - q11EdgeS004G011082P04LogDown) / q11EdgeS004G011082P04LogDown)) + ((q11EdgeS004G011082P04LogK : Rat) * L2.hi))) = q11EdgeS004G011082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G011082P04LogValue : QI := ⟨((491329965961 : Rat) / 549755813888), ((245664982981 : Rat) / 274877906944)⟩
theorem q11EdgeS004G011082P04LogValue_exact : logI q11EdgeS004G011082P04LogArgument = q11EdgeS004G011082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P04LogArgument q11EdgeS004G011082P04LogK q11EdgeS004G011082P04LogPositive q11EdgeS004G011082P04LogValue q11EdgeS004G011082P04LogK_exact q11EdgeS004G011082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P04LogArgument = N3.frac (74868025230128391208349139697391738206022281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (74868025230128391208349139697391738206022281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74868025230128391208349139697391738206022280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P04LogPositive.lo = N3.frac (491329965961) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G011082P04LogPositive.hi = N3.frac (245664982981) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G011082P04LogValue.lo = N3.frac (491329965961) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G011082P04LogValue.hi = N3.frac (245664982981) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (491329965961 : Int) * 549755813888 = (491329965961 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G011082P04LogPositive.lo = q11EdgeS004G011082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (245664982981 : Int) * 274877906944 = (245664982981 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G011082P04LogPositive.hi = q11EdgeS004G011082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P04AtanMagnitude : Rat := ((7800841997707580766659 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082P04AtanReduced : Rat := ((3743646532050000000000 : Rat) / 7800841997707580766659)
def q11EdgeS004G011082P04AtanRatio : Rat := ((-313548933607580766659 : Rat) / 19345330527465161533318)
def q11EdgeS004G011082P04AtanDown : Rat := ((-17820874029 : Rat) / 1099511627776)
def q11EdgeS004G011082P04AtanUp : Rat := ((-4455218507 : Rat) / 274877906944)
def q11EdgeS004G011082P04AtanIndex : Nat := 2
theorem q11EdgeS004G011082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P04AtanArgument = q11EdgeS004G011082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P04AtanArgument = N3.frac (7800841997707580766659) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (7800841997707580766659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7800841997707580766659 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P04AtanMagnitude = N3.frac (7800841997707580766659) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7800841997707580766659 : Int) * 3743646532050000000000 = (7800841997707580766659 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P04AtanArgument = q11EdgeS004G011082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P04AtanMagnitude = q11EdgeS004G011082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P04AtanMagnitude = N3.frac (7800841997707580766659) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (7800841997707580766659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4057195465657580766658 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (7800841997707580766659 : Int) = (3743646532050000000000 : Int) * 1 * (7800841997707580766659 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P04AtanMagnitude) = N3.frac (3743646532050000000000) (7800841997707580766659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P04AtanReduced = N3.frac (3743646532050000000000) (7800841997707580766659) := rfl
  have hInt14 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 7800841997707580766659 = (3743646532050000000000 : Int) * 7800841997707580766659 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P04AtanMagnitude) = q11EdgeS004G011082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P04AtanIndex_exact : atIdx q11EdgeS004G011082P04AtanReduced = q11EdgeS004G011082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P04AtanReduced = N3.frac (3743646532050000000000) (7800841997707580766659) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7800841997707580766659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7800841997707580766658 rfl
  have hInt12 : (1 : Int) * 7800841997707580766659 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22148330258692419233341 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7800841997707580766659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7800841997707580766658 rfl
  have hInt24 : (3 : Int) * 7800841997707580766659 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6546646263277257700023 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7800841997707580766659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7800841997707580766658 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3743646532050000000000 : Int) * 8 < (5 : Int) * 7800841997707580766659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9055037732137903833294 rfl
  have hBridge37 : q11EdgeS004G011082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G011082P04AtanIndex]
theorem q11EdgeS004G011082P04AtanRatio_exact : (q11EdgeS004G011082P04AtanReduced - (q11EdgeS004G011082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P04AtanReduced * ((q11EdgeS004G011082P04AtanIndex : Rat) / 4)) = q11EdgeS004G011082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P04AtanReduced = N3.frac (3743646532050000000000) (7800841997707580766659) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G011082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15601683995415161533318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 2 - (1 : Int) * 7800841997707580766659) * (15601683995415161533318 : Int) = (-313548933607580766659 : Int) * 7800841997707580766659 * 2 := rfl
  have hBridge16 : (q11EdgeS004G011082P04AtanReduced - ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-313548933607580766659) (15601683995415161533318) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (1 : Int) * (7800841997707580766659 : Int) = (1871823266025000000000 : Int) * 7800841997707580766659 * 2 := rfl
  have hBridge22 : (q11EdgeS004G011082P04AtanReduced * ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1871823266025000000000) (7800841997707580766659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7800841997707580766659 + (1871823266025000000000 : Int) * 1) * (7800841997707580766659 : Int) = (9672665263732580766659 : Int) * 1 * 7800841997707580766659 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P04AtanReduced * ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9672665263732580766659) (7800841997707580766659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15601683995415161533318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7800841997707580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19345330527465161533318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9672665263732580766659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-313548933607580766659 : Int) * 7800841997707580766659 * (19345330527465161533318 : Int) = (-313548933607580766659 : Int) * 15601683995415161533318 * (9672665263732580766659 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P04AtanReduced - ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P04AtanReduced * ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-313548933607580766659) (19345330527465161533318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P04AtanRatio = N3.frac (-313548933607580766659) (19345330527465161533318) := rfl
  have hInt35 : (19345330527465161533318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19345330527465161533318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-313548933607580766659 : Int) * 19345330527465161533318 = (-313548933607580766659 : Int) * 19345330527465161533318 := rfl
  have hBridge38 : ((q11EdgeS004G011082P04AtanReduced - ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P04AtanReduced * ((q11EdgeS004G011082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P04AtanDown_exact : rdn q11EdgeS004G011082P04AtanRatio = q11EdgeS004G011082P04AtanDown := by
  have hBridge1 : q11EdgeS004G011082P04AtanRatio = N3.frac (-313548933607580766659) (19345330527465161533318) := rfl
  have hInt2 : 0 < (19345330527465161533318 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-17820874029 : Int) * 19345330527465161533318 ≤ (-313548933607580766659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024687608769445277838 rfl
  have hInt4 : (-313548933607580766659 : Int) * 1099511627776 < ((-17820874029 : Int)+1) * 19345330527465161533318 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18320642918695716255479 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P04AtanRatio) = N3.frac (-17820874029) 1099511627776 := root129_rdn_cert (-17820874029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17820874029 : Int) * 1099511627776 = (-17820874029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P04AtanRatio) = q11EdgeS004G011082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P04AtanUp_exact : rup q11EdgeS004G011082P04AtanRatio = q11EdgeS004G011082P04AtanUp := by
  have hBridge1 : q11EdgeS004G011082P04AtanRatio = N3.frac (-313548933607580766659) (19345330527465161533318) := rfl
  have hInt2 : 0 < (19345330527465161533318 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-17820874028 : Int)-1) * 19345330527465161533318 < (-313548933607580766659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024687608769445277837 rfl
  have hInt4 : (-313548933607580766659 : Int) * 1099511627776 ≤ (-17820874028 : Int) * 19345330527465161533318 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18320642918695716255480 rfl
  have hBridge5 : (rup q11EdgeS004G011082P04AtanRatio) = N3.frac (-17820874028) 1099511627776 := root129_rup_cert (-17820874028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P04AtanUp = N3.frac (-4455218507) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17820874028 : Int) * 274877906944 = (-4455218507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P04AtanRatio) = q11EdgeS004G011082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P04AtanH0 : Rat := ((142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G011082P04AtanH1 : Rat := ((117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G011082P04AtanH2 : Rat := ((19431671573481375671368243008626074620948698181652819776946032379318114211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G011082P04AtanH3 : Rat := ((16073233939818927242864350019770291926995555662455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G011082P04AtanH4 : Rat := ((13295325763800503541532367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P04AtanP1 : Rat := ((317583551157486692841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082P04AtanP2 : Rat := ((100859311965799967320184175203995480651281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082P04AtanP3 : Rat := ((32031258461399543660940579685492717233086177456111449480179321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082P04AtanP4 : Rat := ((10172600810214560468242161484025358045604078868157531009185895482497160843926940961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082P04AtanP5 : Rat := ((3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082P04AtanP6 : Rat := ((1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082P04AtanH6_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 6 0 = q11EdgeS004G011082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P04AtanH5_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 5 1 = q11EdgeS004G011082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-317583551157486692841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH6)) = q11EdgeS004G011082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P04AtanDown ^ 2) 5 0 q11EdgeS004G011082P04AtanH6 q11EdgeS004G011082P04AtanH5 q11EdgeS004G011082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4461f33896867ecd : q11EdgeS004G011082P04AtanH4 = N3.frac (13295325763800503541532367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanH4_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 4 2 = q11EdgeS004G011082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH4 = N3.frac (13295325763800503541532367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4461f33896867ecd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-317583551157486692841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-317583551157486692841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH5) = N3.frac (-317583551157486692841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-317583551157486692841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295325763800503541532367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH5)) = N3.frac (13295325763800503541532367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295325763800503541532367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295325763800503541532367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH5)) = q11EdgeS004G011082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P04AtanDown ^ 2) 4 1 q11EdgeS004G011082P04AtanH5 q11EdgeS004G011082P04AtanH4 q11EdgeS004G011082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00230fc785795ccf : q11EdgeS004G011082P04AtanH3 = N3.frac (16073233939818927242864350019770291926995555662455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanH3_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 3 3 = q11EdgeS004G011082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH3 = N3.frac (16073233939818927242864350019770291926995555662455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00230fc785795ccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P04AtanH4 = N3.frac (13295325763800503541532367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4461f33896867ecd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-317583551157486692841 : Int) * (13295325763800503541532367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-469152974429265339454734301260184174243187183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH4) = N3.frac (-469152974429265339454734301260184174243187183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-469152974429265339454734301260184174243187183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073233939818927242864350019770291926995555662455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH4)) = N3.frac (16073233939818927242864350019770291926995555662455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073233939818927242864350019770291926995555662455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073233939818927242864350019770291926995555662455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH4)) = q11EdgeS004G011082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P04AtanDown ^ 2) 3 2 q11EdgeS004G011082P04AtanH4 q11EdgeS004G011082P04AtanH3 q11EdgeS004G011082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_beea29cfa40b2cbe : q11EdgeS004G011082P04AtanH2 = N3.frac (19431671573481375671368243008626074620948698181652819776946032379318114211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanH2_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 2 4 = q11EdgeS004G011082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH2 = N3.frac (19431671573481375671368243008626074620948698181652819776946032379318114211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_beea29cfa40b2cbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P04AtanH3 = N3.frac (16073233939818927242864350019770291926995555662455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00230fc785795ccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-317583551157486692841 : Int) * (16073233939818927242864350019770291926995555662455 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-729227816170390809605899909205810630724936795797752478327166980140665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH3) = N3.frac (-729227816170390809605899909205810630724936795797752478327166980140665) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-729227816170390809605899909205810630724936795797752478327166980140665 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19431671573481375671368243008626074620948698181652819776946032379318114211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH3)) = N3.frac (19431671573481375671368243008626074620948698181652819776946032379318114211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19431671573481375671368243008626074620948698181652819776946032379318114211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19431671573481375671368243008626074620948698181652819776946032379318114211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH3)) = q11EdgeS004G011082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P04AtanDown ^ 2) 2 3 q11EdgeS004G011082P04AtanH3 q11EdgeS004G011082P04AtanH2 q11EdgeS004G011082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35d4f3a2af6bfb95 : q11EdgeS004G011082P04AtanH1 = N3.frac (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanH1_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 1 5 = q11EdgeS004G011082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH1 = N3.frac (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35d4f3a2af6bfb95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P04AtanH2 = N3.frac (19431671573481375671368243008626074620948698181652819776946032379318114211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_beea29cfa40b2cbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-317583551157486692841 : Int) * (19431671573481375671368243008626074620948698181652819776946032379318114211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-6171179263232202410558188214701293054213206884609438688478321748298255604108255514775114063451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH2) = N3.frac (-6171179263232202410558188214701293054213206884609438688478321748298255604108255514775114063451) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-6171179263232202410558188214701293054213206884609438688478321748298255604108255514775114063451 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH2)) = N3.frac (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH2)) = q11EdgeS004G011082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P04AtanDown ^ 2) 1 4 q11EdgeS004G011082P04AtanH2 q11EdgeS004G011082P04AtanH1 q11EdgeS004G011082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3945ba1582f616e : q11EdgeS004G011082P04AtanH0 = N3.frac (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanH0_exact : hsum (-q11EdgeS004G011082P04AtanDown ^ 2) 0 6 = q11EdgeS004G011082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge8 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (-317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P04AtanH0 = N3.frac (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3945ba1582f616e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P04AtanH1 = N3.frac (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35d4f3a2af6bfb95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-317583551157486692841 : Int) * (117460773437860357924494519274681262423986109108962074031021853464977190151122905484718589439321327 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-12434536516700226353022188366665469446990686063014012290396875578416983841397737752558483085720705591015120410916506669 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH1) = N3.frac (-12434536516700226353022188366665469446990686063014012290396875578416983841397737752558483085720705591015120410916506669) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-12434536516700226353022188366665469446990686063014012290396875578416983841397737752558483085720705591015120410916506669 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH1)) = N3.frac (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P04AtanDown ^ 2)) * q11EdgeS004G011082P04AtanH1)) = q11EdgeS004G011082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P04AtanDown ^ 2) 0 5 q11EdgeS004G011082P04AtanH1 q11EdgeS004G011082P04AtanH0 q11EdgeS004G011082P04AtanH1_exact hBridge33
theorem q11EdgeS004G011082P04AtanP0_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6b9e572ef54c1b9 : q11EdgeS004G011082P04AtanP1 = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanP1_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP1 = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6b9e572ef54c1b9
  have hBridge2 : q11EdgeS004G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge10 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (317583551157486692841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04AtanP0 * (q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317583551157486692841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (317583551157486692841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P04AtanP0 * (q11EdgeS004G011082P04AtanDown ^ 2)) = q11EdgeS004G011082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04AtanDown ^ 2) 0 q11EdgeS004G011082P04AtanP0 q11EdgeS004G011082P04AtanP1 q11EdgeS004G011082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_acc5526a4253976d : q11EdgeS004G011082P04AtanP2 = N3.frac (100859311965799967320184175203995480651281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanP2_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP2 = N3.frac (100859311965799967320184175203995480651281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acc5526a4253976d
  have hBridge2 : q11EdgeS004G011082P04AtanP1 = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6b9e572ef54c1b9
  have hBridge3 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge10 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (317583551157486692841 : Int) * (317583551157486692841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (100859311965799967320184175203995480651281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04AtanP1 * (q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (100859311965799967320184175203995480651281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100859311965799967320184175203995480651281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (100859311965799967320184175203995480651281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P04AtanP1 * (q11EdgeS004G011082P04AtanDown ^ 2)) = q11EdgeS004G011082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04AtanDown ^ 2) 1 q11EdgeS004G011082P04AtanP1 q11EdgeS004G011082P04AtanP2 q11EdgeS004G011082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_276f2ec19227dc9b : q11EdgeS004G011082P04AtanP3 = N3.frac (32031258461399543660940579685492717233086177456111449480179321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanP3_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP3 = N3.frac (32031258461399543660940579685492717233086177456111449480179321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_276f2ec19227dc9b
  have hBridge2 : q11EdgeS004G011082P04AtanP2 = N3.frac (100859311965799967320184175203995480651281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acc5526a4253976d
  have hBridge3 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge10 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100859311965799967320184175203995480651281 : Int) * (317583551157486692841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (32031258461399543660940579685492717233086177456111449480179321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04AtanP2 * (q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (32031258461399543660940579685492717233086177456111449480179321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32031258461399543660940579685492717233086177456111449480179321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (32031258461399543660940579685492717233086177456111449480179321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P04AtanP2 * (q11EdgeS004G011082P04AtanDown ^ 2)) = q11EdgeS004G011082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04AtanDown ^ 2) 2 q11EdgeS004G011082P04AtanP2 q11EdgeS004G011082P04AtanP3 q11EdgeS004G011082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58f85f7365e07177 : q11EdgeS004G011082P04AtanP4 = N3.frac (10172600810214560468242161484025358045604078868157531009185895482497160843926940961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanP4_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP4 = N3.frac (10172600810214560468242161484025358045604078868157531009185895482497160843926940961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58f85f7365e07177
  have hBridge2 : q11EdgeS004G011082P04AtanP3 = N3.frac (32031258461399543660940579685492717233086177456111449480179321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_276f2ec19227dc9b
  have hBridge3 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge10 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32031258461399543660940579685492717233086177456111449480179321 : Int) * (317583551157486692841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10172600810214560468242161484025358045604078868157531009185895482497160843926940961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04AtanP3 * (q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (10172600810214560468242161484025358045604078868157531009185895482497160843926940961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10172600810214560468242161484025358045604078868157531009185895482497160843926940961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10172600810214560468242161484025358045604078868157531009185895482497160843926940961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P04AtanP3 * (q11EdgeS004G011082P04AtanDown ^ 2)) = q11EdgeS004G011082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04AtanDown ^ 2) 3 q11EdgeS004G011082P04AtanP3 q11EdgeS004G011082P04AtanP4 q11EdgeS004G011082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6965c85beadad803 : q11EdgeS004G011082P04AtanP5 = N3.frac (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanP5_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP5 = N3.frac (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6965c85beadad803
  have hBridge2 : q11EdgeS004G011082P04AtanP4 = N3.frac (10172600810214560468242161484025358045604078868157531009185895482497160843926940961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58f85f7365e07177
  have hBridge3 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge10 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10172600810214560468242161484025358045604078868157531009185895482497160843926940961 : Int) * (317583551157486692841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04AtanP4 * (q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P04AtanP4 * (q11EdgeS004G011082P04AtanDown ^ 2)) = q11EdgeS004G011082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04AtanDown ^ 2) 4 q11EdgeS004G011082P04AtanP4 q11EdgeS004G011082P04AtanP5 q11EdgeS004G011082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80a5cabe4646577a : q11EdgeS004G011082P04AtanP6 = N3.frac (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanP6_exact : (q11EdgeS004G011082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P04AtanP6 = N3.frac (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_80a5cabe4646577a
  have hBridge2 : q11EdgeS004G011082P04AtanP5 = N3.frac (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6965c85beadad803
  have hBridge3 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17820874029 : Int) * (-17820874029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (317583551157486692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P04AtanDown ^ 2) = (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanDown) := pow_two q11EdgeS004G011082P04AtanDown
  have hBridge10 : (q11EdgeS004G011082P04AtanDown ^ 2) = N3.frac (317583551157486692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3230650689815466444600936591780077403009985597816627164296134328090898559554034556443827002369748360201 : Int) * (317583551157486692841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P04AtanP5 * (q11EdgeS004G011082P04AtanDown ^ 2)) = N3.frac (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P04AtanP5 * (q11EdgeS004G011082P04AtanDown ^ 2)) = q11EdgeS004G011082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P04AtanDown ^ 2) 5 q11EdgeS004G011082P04AtanP5 q11EdgeS004G011082P04AtanP6 q11EdgeS004G011082P04AtanP5_exact hBridge19
def q11EdgeS004G011082P04AtanSeries : QI := ⟨((-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267 : Rat) / (715 * 2 ^ 520)), ((-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G011082P04AtanShifted : QI := ⟨((104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301 : Rat) / (68187713623046875 * 2 ^ 520)), ((20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G011082P04AtanPositive : QI := ⟨((52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177 : Rat) / (13637542724609375 * 2 ^ 520)), ((262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G011082P04AtanValue : QI := ⟨((1235142202657 : Rat) / 1099511627776), ((1235142202659 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_989615541d07e317 : q11EdgeS004G011082P04AtanSeries.lo = N3.frac (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5423925868defdd : q11EdgeS004G011082P04AtanSeries.hi = N3.frac (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanSeries_exact : atser q11EdgeS004G011082P04AtanRatio = q11EdgeS004G011082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P04AtanRatio q11EdgeS004G011082P04AtanDown q11EdgeS004G011082P04AtanUp q11EdgeS004G011082P04AtanH0 q11EdgeS004G011082P04AtanP6 q11EdgeS004G011082P04AtanSeries
    q11EdgeS004G011082P04AtanDown_exact q11EdgeS004G011082P04AtanUp_exact q11EdgeS004G011082P04AtanH0_exact q11EdgeS004G011082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P04AtanDown = N3.frac (-17820874029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P04AtanUp = N3.frac (-4455218507) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G011082P04AtanH0 = N3.frac (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3945ba1582f616e
  have hBridge7 : q11EdgeS004G011082P04AtanP6 = N3.frac (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_80a5cabe4646577a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17820874029 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17820874028 rfl
  have hBridge11 : q11EdgeS004G011082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-17820874029 : Int) * (142011308758263272204722532271798987618686827919544279193395867734157202227084867966877935947321860023383659338090195629011 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-2530765644074434186777697346513616947562348646755798746593113487619561161371957683929829040936753647394691187401154897744571448855319 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanH0) = N3.frac (-2530765644074434186777697346513616947562348646755798746593113487619561161371957683929829040936753647394691187401154897744571448855319) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082P04AtanDown) = N3.frac (17820874029) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17820874029) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17820874029 : Int) * (1026001518620979861061243351675364436553355770004500872379407677954228764215682530188316097575238759601806992864438316021041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) = N3.frac (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) / (13 : Rat)) = N3.frac (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-2530765644074434186777697346513616947562348646755798746593113487619561161371957683929829040936753647394691187401154897744571448855319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanH0) - (((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) / (13 : Rat))) = N3.frac (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-2530765644074434186777697346513616947562348646755798746593113487619561161371957683929829040936753647394691187401154897744571448855319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18284243816907179900518340024320415726483916114470506809694029722457711234936021356741970822521202284462016620608457103651864174444189 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-39773603096697993190251516625659176437789256331610225492175540017661607213297985185348874729346638442124615004937179118397257690247476142042471996734082321477 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanH0) + (((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) / (13 : Rat))) = N3.frac (-39773603096697993190251516625659176437789256331610225492175540017661607213297985185348874729346638442124615004937179118397257690247476142042471996734082321477) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-4455218507 : Int) * 1099511627776 - (-17820874029 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G011082P04AtanUp - q11EdgeS004G011082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-39773603096697993190251516625659176437789256331610225492175540017661607213297985185348874729346638442124615004937179118397257690247476142042471996734082321477 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanH0) + (((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P04AtanUp - q11EdgeS004G011082P04AtanDown)) = N3.frac (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082P04AtanSeries.lo = N3.frac (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_989615541d07e317
  have hBridge53 : q11EdgeS004G011082P04AtanSeries.hi = N3.frac (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5423925868defdd
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanH0) - (((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) / (13 : Rat))) = q11EdgeS004G011082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082P04AtanDown * q11EdgeS004G011082P04AtanH0) + (((-q11EdgeS004G011082P04AtanDown) * q11EdgeS004G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P04AtanUp - q11EdgeS004G011082P04AtanDown)) = q11EdgeS004G011082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d14a1b3a54d19c21 : q11EdgeS004G011082P04AtanShifted.lo = N3.frac (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ae3e5c981e3711f : q11EdgeS004G011082P04AtanShifted.hi = N3.frac (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanShifted_exact : atanS q11EdgeS004G011082P04AtanReduced = q11EdgeS004G011082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P04AtanReduced q11EdgeS004G011082P04AtanRatio q11EdgeS004G011082P04AtanIndex q11EdgeS004G011082P04AtanSeries q11EdgeS004G011082P04AtanShifted
    q11EdgeS004G011082P04AtanIndex_exact q11EdgeS004G011082P04AtanRatio_exact q11EdgeS004G011082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P04AtanSeries.lo = N3.frac (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_989615541d07e317
  have hBridge9 : q11EdgeS004G011082P04AtanSeries.hi = N3.frac (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5423925868defdd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-39773603096697993190253527892479036227578313349012900737905453248434198969047051528618345077582481404473856621727656450648548512075743072323873701793271182267 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G011082P04AtanSeries.lo) = N3.frac (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-39773603094465942976775582180221334418487142422999977820170085644797309987165844392092742310960619578434218245557902862645451954877230839431780872740084845637 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G011082P04AtanSeries.hi) = N3.frac (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P04AtanShifted.lo = N3.frac (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d14a1b3a54d19c21
  have hBridge21 : q11EdgeS004G011082P04AtanShifted.hi = N3.frac (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ae3e5c981e3711f
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G011082P04AtanSeries.lo) = q11EdgeS004G011082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G011082P04AtanSeries.hi) = q11EdgeS004G011082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_534e379a916720b4 : q11EdgeS004G011082P04AtanPositive.lo = N3.frac (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95ce6649defd04b6 : q11EdgeS004G011082P04AtanPositive.hi = N3.frac (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P04AtanPositive_exact : atanP q11EdgeS004G011082P04AtanMagnitude = q11EdgeS004G011082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P04AtanMagnitude q11EdgeS004G011082P04AtanReduced q11EdgeS004G011082P04AtanShifted q11EdgeS004G011082P04AtanPositive
    q11EdgeS004G011082P04AtanReduced_exact q11EdgeS004G011082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P04AtanMagnitude = N3.frac (7800841997707580766659) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (7800841997707580766659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4057195465657580766658 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P04AtanShifted.lo = N3.frac (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d14a1b3a54d19c21
  have hBridge24 : q11EdgeS004G011082P04AtanShifted.hi = N3.frac (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ae3e5c981e3711f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (20944484845234836115713484302936413796764984180166665180517017086771742023637336075024528278215891429456843437956221952891736656196967714098132522517197244625571132674604687 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P04AtanShifted.hi) = N3.frac (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (104722424225961315682181073660472703636706810200065377657259120437192934755624526766496806501220589133456563929768843262897758752050267624785214086226133905623640879216789301 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P04AtanShifted.lo) = N3.frac (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P04AtanPositive.lo = N3.frac (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_534e379a916720b4
  have hBridge46 : q11EdgeS004G011082P04AtanPositive.hi = N3.frac (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ce6649defd04b6
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P04AtanShifted.hi) = q11EdgeS004G011082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P04AtanShifted.lo) = q11EdgeS004G011082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P04AtanValue_exact : atanI q11EdgeS004G011082P04AtanArgument = q11EdgeS004G011082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P04AtanArgument q11EdgeS004G011082P04AtanMagnitude q11EdgeS004G011082P04AtanPositive q11EdgeS004G011082P04AtanValue
    q11EdgeS004G011082P04AtanMagnitude_exact q11EdgeS004G011082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P04AtanArgument = N3.frac (7800841997707580766659) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (7800841997707580766659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7800841997707580766659 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P04AtanPositive.lo = N3.frac (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_534e379a916720b4
  have hBridge10 : q11EdgeS004G011082P04AtanPositive.hi = N3.frac (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ce6649defd04b6
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1235142202657 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22257406733479583192303367997814326667447385870972265633674761535442742483468051877866410312834308601681281640542642994791165734172830676549794356169879949112399563275108352 rfl
  have hInt13 : (52583683340354043027057844674414057495074485070410879447698164902665137830917272345955173143053592226056416327116327553172483075421229414178387388526024800274380993459192177 : Int) * 1099511627776 < ((1235142202657 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24552078959435245548885244666820341209250595387443560855936305028331970805118794256964352007426120845576397942481466020640641034433330444112803588358196850887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P04AtanPositive.lo) = N3.frac (1235142202657) 1099511627776 := root129_rdn_cert (1235142202657 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1235142202659 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111287035211636026860431968463433474283068663165590328756651713445026323933735731062961415666498144236030906290839023982319882345824337721409017323290626155634922051457777663 rfl
  have hInt17 : (262918416701983080032845808368602523541020251369438212180734239041451860179388792002496068437341500297480503953600415003604781895616320741983180638205130346892684700065396939 : Int) * 1099511627776 ≤ (1235142202659 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122760393252938116845511094859739865100421243126488803691403619373847242509198499611192395934804003000257491624281521094839151497206467881903972399349757844365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS004G011082P04AtanPositive.hi) = N3.frac (1235142202659) 1099511627776 := root129_rup_cert (1235142202659 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P04AtanValue.lo = N3.frac (1235142202657) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082P04AtanValue.hi = N3.frac (1235142202659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1235142202657 : Int) * 1099511627776 = (1235142202657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P04AtanPositive.lo) = q11EdgeS004G011082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1235142202659 : Int) * 1099511627776 = (1235142202659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P04AtanPositive.hi) = q11EdgeS004G011082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P04 : EV := ⟨⟨((-5438305155 : Rat) / 274877906944), ((-2719152577 : Rat) / 137438953472)⟩, ⟨((491329965961 : Rat) / 1099511627776), ((245664982981 : Rat) / 549755813888)⟩, ⟨((1235142202657 : Rat) / 1099511627776), ((1235142202659 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082P04AtU_exact : edge q11EdgeS004G011082P04U q11EdgeS004G011082Y = q11EdgeS004G011082P04 := by
  refine q11Edge082_exact q11EdgeS004G011082P04U q11EdgeS004G011082Y q11EdgeS004G011082P04LogArgument q11EdgeS004G011082P04AtanArgument q11EdgeS004G011082P04LogValue q11EdgeS004G011082P04AtanValue q11EdgeS004G011082P04
    q11EdgeS004G011082P04LogArgument_exact q11EdgeS004G011082P04AtanArgument_exact q11EdgeS004G011082P04LogValue_exact q11EdgeS004G011082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P04U = N3.frac (7800841997707580766659) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (7800841997707580766659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7800841997707580766659 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P04LogValue.lo = N3.frac (491329965961) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G011082P04LogValue.hi = N3.frac (245664982981) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (491329965961 : Int) * (1099511627776 : Int) = (491329965961 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) = N3.frac (491329965961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (245664982981 : Int) * (549755813888 : Int) = (245664982981 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) = N3.frac (245664982981) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P04AtanValue.lo = N3.frac (1235142202657) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082P04AtanValue.hi = N3.frac (1235142202659) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((491329965961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-608181661815 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) - (1 : Rat)) = N3.frac (-608181661815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7800841997707580766659 : Int) * (-608181661815 : Int) * (1217049690055046036613146607616000 : Int) = (-948865809944408178218000473085217 : Int) * 5534501224497244205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) - (1 : Rat))) = N3.frac (-948865809944408178218000473085217) (1217049690055046036613146607616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1235142202657 : Int) * (9508200703555047161040207872 : Int) = (7224899724321056790088828125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.lo) = N3.frac (7224899724321056790088828125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1217049690055046036613146607616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-948865809944408178218000473085217 : Int) * 9508200703555047161040207872 + (7224899724321056790088828125 : Int) * 1217049690055046036613146607616000) * (1217049690055046036613146607616000 : Int) = (-24078645231312909086630473085217 : Int) * 1217049690055046036613146607616000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.lo)) = N3.frac (-24078645231312909086630473085217) (1217049690055046036613146607616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((245664982981 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-304090830907 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) - (1 : Rat)) = N3.frac (-304090830907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7800841997707580766659 : Int) * (-304090830907 : Int) * (3042624225137615091532866519040000 : Int) = (-2372164524857120024546147392329713 : Int) * 5534501224497244205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2372164524857120024546147392329713) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1235142202659 : Int) * (9508200703555047161040207872 : Int) = (7224899724332755685501484375 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.hi) = N3.frac (7224899724332755685501484375) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2372164524857120024546147392329713 : Int) * 9508200703555047161040207872 + (7224899724332755685501484375 : Int) * 3042624225137615091532866519040000) * (3042624225137615091532866519040000 : Int) = (-60196613070638205185672392329713 : Int) * 3042624225137615091532866519040000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.hi)) = N3.frac (-60196613070638205185672392329713) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1217049690055046036613146607616000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-21753220620 : Int) * 1217049690055046036613146607616000 ≤ (-24078645231312909086630473085217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348359663259402886943519809732608 rfl
  have hInt80 : (-24078645231312909086630473085217 : Int) * 1099511627776 < ((-21753220620 : Int)+1) * 1217049690055046036613146607616000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868690026795643149669626797883391 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.lo))) = N3.frac (-21753220620) 1099511627776 := root129_rdn_cert (-21753220620 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3042624225137615091532866519040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-21753220616 : Int)-1) * 3042624225137615091532866519040000 < (-60196613070638205185672392329713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147767616469357691583113526771711 rfl
  have hInt84 : (-60196613070638205185672392329713 : Int) * 1099511627776 ≤ (-21753220616 : Int) * 3042624225137615091532866519040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2894856608668257399949752992268288 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.hi))) = N3.frac (-21753220616) 1099511627776 := root129_rup_cert (-21753220616 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P04.g.lo = N3.frac (-5438305155) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-21753220620 : Int) * 274877906944 = (-5438305155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.lo))) = q11EdgeS004G011082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P04.g.hi = N3.frac (-2719152577) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-21753220616 : Int) * 137438953472 = (-2719152577 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P04AtanValue.hi))) = q11EdgeS004G011082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P04.l.lo = N3.frac (491329965961) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (491329965961 : Int) * 1099511627776 = (491329965961 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.lo) = q11EdgeS004G011082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P04.l.hi = N3.frac (245664982981) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (245664982981 : Int) * 549755813888 = (245664982981 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P04LogValue.hi) = q11EdgeS004G011082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P04.a.lo = N3.frac (1235142202657) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1235142202657 : Int) * 1099511627776 = (1235142202657 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082P04AtanValue.lo = q11EdgeS004G011082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P04.a.hi = N3.frac (1235142202659) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1235142202659 : Int) * 1099511627776 = (1235142202659 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082P04AtanValue.hi = q11EdgeS004G011082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P04_exact : edge (q11EdgeS004G011082X - pinnedEdge 4) q11EdgeS004G011082Y = q11EdgeS004G011082P04 := by
  rw [q11EdgeS004G011082P04U_exact]
  exact q11EdgeS004G011082P04AtU_exact

end Li2Lean.P0.Q11Data
end
