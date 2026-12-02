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
def q11EdgeS004G011082P06U : Rat := ((6417216691583269715409 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082P06LogArgument : Rat := ((55195559423664917464697612944151295852037281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082P06AtanArgument : Rat := ((2139072230527756571803 : Rat) / 1247882177350000000000)
theorem q11EdgeS004G011082P06U_exact : q11EdgeS004G011082X - pinnedEdge 6 = q11EdgeS004G011082P06U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (32 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (6417216691583269715409 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 6) = N3.frac (6417216691583269715409) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P06U = N3.frac (6417216691583269715409) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6417216691583269715409 : Int) * 5534501224497244205000 = (6417216691583269715409 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 6) = q11EdgeS004G011082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P06LogArgument_exact : q11EdgeS004G011082P06U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P06LogArgument := by
  have hBridge1 : q11EdgeS004G011082P06U = N3.frac (6417216691583269715409) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6417216691583269715409 : Int) * (6417216691583269715409 : Int) * (30630703803961495498646065639406082025000000 : Int) = (41180670066734925787495112944151295852037281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082P06U * q11EdgeS004G011082P06U) = N3.frac (41180670066734925787495112944151295852037281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06U ^ 2) = (q11EdgeS004G011082P06U * q11EdgeS004G011082P06U) := pow_two q11EdgeS004G011082P06U
  have hBridge8 : (q11EdgeS004G011082P06U ^ 2) = N3.frac (41180670066734925787495112944151295852037281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41180670066734925787495112944151295852037281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (55195559423664917464697612944151295852037281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P06U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (55195559423664917464697612944151295852037281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P06LogArgument = N3.frac (55195559423664917464697612944151295852037281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55195559423664917464697612944151295852037281 : Int) * 30630703803961495498646065639406082025000000 = (55195559423664917464697612944151295852037281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P06U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P06AtanArgument_exact : q11EdgeS004G011082P06U / q11EdgeS004G011082Y = q11EdgeS004G011082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P06U = N3.frac (6417216691583269715409) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6417216691583269715409 : Int) * 1106900244899448841 * (1247882177350000000000 : Int) = (2139072230527756571803 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P06U / q11EdgeS004G011082Y) = N3.frac (2139072230527756571803) (1247882177350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P06AtanArgument = N3.frac (2139072230527756571803) (1247882177350000000000) := rfl
  have hInt10 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2139072230527756571803 : Int) * 1247882177350000000000 = (2139072230527756571803 : Int) * 1247882177350000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P06U / q11EdgeS004G011082Y) = q11EdgeS004G011082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P06LogK : Int := 1
def q11EdgeS004G011082P06LogDown : Rat := ((495321294087 : Rat) / 549755813888)
def q11EdgeS004G011082P06LogUp : Rat := ((990642588175 : Rat) / 1099511627776)
def q11EdgeS004G011082P06LogY : Rat := ((-54434519801 : Rat) / 1045077107975)
theorem q11EdgeS004G011082P06LogK_exact : logRed q11EdgeS004G011082P06LogArgument = q11EdgeS004G011082P06LogK := by
  have hBridge1 : q11EdgeS004G011082P06LogArgument = N3.frac (55195559423664917464697612944151295852037281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4428945601435659068852099418968408313169121 : Int) * 55195559423664917464697612944151295852037281 + (-7980819888853004267612975140039308358611254 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P06LogArgument.num = (55195559423664917464697612944151295852037281 : Int) ∧ q11EdgeS004G011082P06LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (4428945601435659068852099418968408313169121) (-7980819888853004267612975140039308358611254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55195559423664917464697612944151295852037281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55195559423664917464697612944151295852037281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55195559423664917464697612944151295852037281 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (55195559423664917464697612944151295852037281 : Int) * 1 * (61261407607922990997292131278812164050000000 : Int) = (55195559423664917464697612944151295852037281 : Int) * 30630703803961495498646065639406082025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P06LogArgument / pow2z (1 : Int)) = N3.frac (55195559423664917464697612944151295852037281) (61261407607922990997292131278812164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (55195559423664917464697612944151295852037281 : Int) * 3 ≤ (4 : Int) * 61261407607922990997292131278812164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79458952160697211595075686282794768643888157 rfl
  have hBridge42 : (q11EdgeS004G011082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (61261407607922990997292131278812164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61261407607922990997292131278812164049999999 rfl
  have hInt45 : (2 : Int) * 61261407607922990997292131278812164050000000 ≤ (55195559423664917464697612944151295852037281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43063863055148770399508576274829559456111843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55195559423664917464697612944151295852037281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G011082P06LogDown_exact : rdn (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK) = q11EdgeS004G011082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogArgument = N3.frac (55195559423664917464697612944151295852037281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61261407607922990997292131278812164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55195559423664917464697612944151295852037281 : Int) * 1 * (61261407607922990997292131278812164050000000 : Int) = (55195559423664917464697612944151295852037281 : Int) * 30630703803961495498646065639406082025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK) = N3.frac (55195559423664917464697612944151295852037281) (61261407607922990997292131278812164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61261407607922990997292131278812164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990642588174 : Int) * 61261407607922990997292131278812164050000000 ≤ (55195559423664917464697612944151295852037281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25543787157585068238336478207389733447117056 rfl
  have hInt18 : (55195559423664917464697612944151295852037281 : Int) * 1099511627776 < ((990642588174 : Int)+1) * 61261407607922990997292131278812164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35717620450337922758955653071422430602882943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK)) = N3.frac (990642588174) 1099511627776 := root129_rdn_cert (990642588174 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P06LogDown = N3.frac (495321294087) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990642588174 : Int) * 549755813888 = (495321294087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK)) = q11EdgeS004G011082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P06LogUp_exact : rup (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK) = q11EdgeS004G011082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogArgument = N3.frac (55195559423664917464697612944151295852037281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61261407607922990997292131278812164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55195559423664917464697612944151295852037281 : Int) * 1 * (61261407607922990997292131278812164050000000 : Int) = (55195559423664917464697612944151295852037281 : Int) * 30630703803961495498646065639406082025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK) = N3.frac (55195559423664917464697612944151295852037281) (61261407607922990997292131278812164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61261407607922990997292131278812164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990642588175 : Int)-1) * 61261407607922990997292131278812164050000000 < (55195559423664917464697612944151295852037281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25543787157585068238336478207389733447117055 rfl
  have hInt18 : (55195559423664917464697612944151295852037281 : Int) * 1099511627776 ≤ (990642588175 : Int) * 61261407607922990997292131278812164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35717620450337922758955653071422430602882944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK)) = N3.frac (990642588175) 1099511627776 := root129_rup_cert (990642588175 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P06LogUp = N3.frac (990642588175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990642588175 : Int) * 1099511627776 = (990642588175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P06LogArgument / pow2z q11EdgeS004G011082P06LogK)) = q11EdgeS004G011082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P06LogY_exact : logCoordinate q11EdgeS004G011082P06LogDown = q11EdgeS004G011082P06LogY := by
  have hBridge1 : q11EdgeS004G011082P06LogDown = N3.frac (495321294087) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((495321294087 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-54434519801 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P06LogDown - (1 : Rat)) = N3.frac (-54434519801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((495321294087 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045077107975 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P06LogDown + (1 : Rat)) = N3.frac (1045077107975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54434519801 : Int) * 549755813888 * (1045077107975 : Int) = (-54434519801 : Int) * 549755813888 * (1045077107975 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P06LogDown - (1 : Rat)) / (q11EdgeS004G011082P06LogDown + (1 : Rat))) = N3.frac (-54434519801) (1045077107975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P06LogDown = ((q11EdgeS004G011082P06LogDown - (1 : Rat)) / (q11EdgeS004G011082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P06LogDown = N3.frac (-54434519801) (1045077107975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt23 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54434519801 : Int) * 1045077107975 = (-54434519801 : Int) * 1045077107975 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P06LogDown = q11EdgeS004G011082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P06LogH0 : Rat := ((1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188 : Rat) / 1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125)
def q11EdgeS004G011082P06LogH1 : Rat := ((329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263 : Rat) / 986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125)
def q11EdgeS004G011082P06LogH2 : Rat := ((180923843885315283134623415055321895695013707875511514031072765266667845088 : Rat) / 902865884802259258700553568434723526902887972532215072376548868684814453125)
def q11EdgeS004G011082P06LogH3 : Rat := ((118343936894186580757651256730328461461448000779663 : Rat) / 826659333852514221823068592423078430255980020703125)
def q11EdgeS004G011082P06LogH4 : Rat := ((12040715830260977044323284 : Rat) / 108126429999725591051461875)
def q11EdgeS004G011082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P06LogP1 : Rat := ((2963116945965461079601 : Rat) / 1092186161613389808600625)
def q11EdgeS004G011082P06LogP2 : Rat := ((8780062035467681195339548974114328458319201 : Rat) / 1192870611619789641880329859196361371220750390625)
def q11EdgeS004G011082P06LogP3 : Rat := ((26016350603922285321494853633652140144462182258132918727327718801 : Rat) / 1302836774606434716739615538866844916165783510147496496935856953369140625)
def q11EdgeS004G011082P06LogP4 : Rat := ((77089489346660881040587111463763055457881913129108626127706033924481193280346005278401 : Rat) / 1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625)
def q11EdgeS004G011082P06LogP5 : Rat := ((228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001 : Rat) / 1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625)
def q11EdgeS004G011082P06LogP6 : Rat := ((676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601 : Rat) / 1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625)
theorem q11EdgeS004G011082P06LogH6_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 6 0 = q11EdgeS004G011082P06LogH6 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P06LogH5_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 5 1 = q11EdgeS004G011082P06LogH5 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2963116945965461079601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1092186161613389808600625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH6)) = q11EdgeS004G011082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 5 0 q11EdgeS004G011082P06LogH6 q11EdgeS004G011082P06LogH5 q11EdgeS004G011082P06LogH6_exact hBridge32
theorem q11EdgeS004G011082P06LogH4_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 4 2 = q11EdgeS004G011082P06LogH4 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH4 = N3.frac (12040715830260977044323284) (108126429999725591051461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12014047777747287894606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2963116945965461079601 : Int) * (1 : Int) * (12014047777747287894606875 : Int) = (2963116945965461079601 : Int) * 1092186161613389808600625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH5) = N3.frac (2963116945965461079601) (12014047777747287894606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12014047777747287894606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108126429999725591051461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12014047777747287894606875 + (2963116945965461079601 : Int) * 9) * (108126429999725591051461875 : Int) = (12040715830260977044323284 : Int) * 9 * 12014047777747287894606875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH5)) = N3.frac (12040715830260977044323284) (108126429999725591051461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108126429999725591051461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108126429999725591051461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12040715830260977044323284 : Int) * 108126429999725591051461875 = (12040715830260977044323284 : Int) * 108126429999725591051461875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH5)) = q11EdgeS004G011082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 4 1 q11EdgeS004G011082P06LogH5 q11EdgeS004G011082P06LogH4 q11EdgeS004G011082P06LogH5_exact hBridge32
theorem q11EdgeS004G011082P06LogH3_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 3 3 = q11EdgeS004G011082P06LogH3 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH3 = N3.frac (118343936894186580757651256730328461461448000779663) (826659333852514221823068592423078430255980020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P06LogH4 = N3.frac (12040715830260977044323284) (108126429999725591051461875) := rfl
  have hInt19 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108126429999725591051461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118094190550359174546152656060439775750854288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2963116945965461079601 : Int) * (12040715830260977044323284 : Int) * (118094190550359174546152656060439775750854288671875 : Int) = (35678049118200887356942952841240815799101729684 : Int) * 1092186161613389808600625 * 108126429999725591051461875 := rfl
  have hBridge23 : ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH4) = N3.frac (35678049118200887356942952841240815799101729684) (118094190550359174546152656060439775750854288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118094190550359174546152656060439775750854288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (826659333852514221823068592423078430255980020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118094190550359174546152656060439775750854288671875 + (35678049118200887356942952841240815799101729684 : Int) * 7) * (826659333852514221823068592423078430255980020703125 : Int) = (118343936894186580757651256730328461461448000779663 : Int) * 7 * 118094190550359174546152656060439775750854288671875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH4)) = N3.frac (118343936894186580757651256730328461461448000779663) (826659333852514221823068592423078430255980020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (826659333852514221823068592423078430255980020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (826659333852514221823068592423078430255980020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118343936894186580757651256730328461461448000779663 : Int) * 826659333852514221823068592423078430255980020703125 = (118343936894186580757651256730328461461448000779663 : Int) * 826659333852514221823068592423078430255980020703125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH4)) = q11EdgeS004G011082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 3 2 q11EdgeS004G011082P06LogH4 q11EdgeS004G011082P06LogH3 q11EdgeS004G011082P06LogH4_exact hBridge32
theorem q11EdgeS004G011082P06LogH2_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 2 4 = q11EdgeS004G011082P06LogH2 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH2 = N3.frac (180923843885315283134623415055321895695013707875511514031072765266667845088) (902865884802259258700553568434723526902887972532215072376548868684814453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P06LogH3 = N3.frac (118343936894186580757651256730328461461448000779663) (826659333852514221823068592423078430255980020703125) := rfl
  have hInt19 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (826659333852514221823068592423078430255980020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2963116945965461079601 : Int) * (118343936894186580757651256730328461461448000779663 : Int) * (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) = (350666924863431394512701368377190314436113369068499555762991529704954463 : Int) * 1092186161613389808600625 * 826659333852514221823068592423078430255980020703125 := rfl
  have hBridge23 : ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH3) = N3.frac (350666924863431394512701368377190314436113369068499555762991529704954463) (902865884802259258700553568434723526902887972532215072376548868684814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 902865884802259258700553568434723526902887972532215072376548868684814453125 + (350666924863431394512701368377190314436113369068499555762991529704954463 : Int) * 5) * (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) = (180923843885315283134623415055321895695013707875511514031072765266667845088 : Int) * 5 * 902865884802259258700553568434723526902887972532215072376548868684814453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH3)) = N3.frac (180923843885315283134623415055321895695013707875511514031072765266667845088) (902865884802259258700553568434723526902887972532215072376548868684814453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180923843885315283134623415055321895695013707875511514031072765266667845088 : Int) * 902865884802259258700553568434723526902887972532215072376548868684814453125 = (180923843885315283134623415055321895695013707875511514031072765266667845088 : Int) * 902865884802259258700553568434723526902887972532215072376548868684814453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH3)) = q11EdgeS004G011082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 2 3 q11EdgeS004G011082P06LogH3 q11EdgeS004G011082P06LogH2 q11EdgeS004G011082P06LogH3_exact hBridge32
theorem q11EdgeS004G011082P06LogH1_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 1 5 = q11EdgeS004G011082P06LogH1 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH1 = N3.frac (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263) (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P06LogH2 = N3.frac (180923843885315283134623415055321895695013707875511514031072765266667845088) (902865884802259258700553568434723526902887972532215072376548868684814453125) := rfl
  have hInt19 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (902865884802259258700553568434723526902887972532215072376548868684814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2963116945965461079601 : Int) * (180923843885315283134623415055321895695013707875511514031072765266667845088 : Int) * (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) = (536098507745787281766754633029610931285302264371489966406062349736216506881433408538532704849888 : Int) * 1092186161613389808600625 * 902865884802259258700553568434723526902887972532215072376548868684814453125 := rfl
  have hBridge23 : ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH2) = N3.frac (536098507745787281766754633029610931285302264371489966406062349736216506881433408538532704849888) (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 + (536098507745787281766754633029610931285302264371489966406062349736216506881433408538532704849888 : Int) * 3) * (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) = (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263 : Int) * 3 * 986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH2)) = N3.frac (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263) (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263 : Int) * 986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 = (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263 : Int) * 986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH2)) = q11EdgeS004G011082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 1 4 q11EdgeS004G011082P06LogH2 q11EdgeS004G011082P06LogH1 q11EdgeS004G011082P06LogH2_exact hBridge32
theorem q11EdgeS004G011082P06LogH0_exact : hsum (q11EdgeS004G011082P06LogY ^ 2) 0 6 = q11EdgeS004G011082P06LogH0 := by
  have hBridge1 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt2 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge6 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge8 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P06LogH0 = N3.frac (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188) (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P06LogH1 = N3.frac (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263) (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125) := rfl
  have hInt19 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2963116945965461079601 : Int) * (329235306899031292667685153700857383610403751022433001695863335976296119395970905840800343007584263 : Int) * (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) = (975562717082658902230377448175965878221942023125964911089844560622570429927372790601175835490230209004629948886957919063 : Int) * 1092186161613389808600625 * 986097625173856516157755197203483318037355346274184535188371820879679708667268417296785430908203125 := rfl
  have hBridge23 : ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH1) = N3.frac (975562717082658902230377448175965878221942023125964911089844560622570429927372790601175835490230209004629948886957919063) (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 + (975562717082658902230377448175965878221942023125964911089844560622570429927372790601175835490230209004629948886957919063 : Int) * 1) * (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) = (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188 : Int) * 1 * 1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH1)) = N3.frac (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188) (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188 : Int) * 1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 = (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188 : Int) * 1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P06LogY ^ 2) * q11EdgeS004G011082P06LogH1)) = q11EdgeS004G011082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 0 5 q11EdgeS004G011082P06LogH1 q11EdgeS004G011082P06LogH0 q11EdgeS004G011082P06LogH1_exact hBridge32
theorem q11EdgeS004G011082P06LogP0_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P06LogP0 := by
  have hBridge1 : q11EdgeS004G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P06LogP1_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P06LogP1 := by
  have hBridge1 : q11EdgeS004G011082P06LogP1 = N3.frac (2963116945965461079601) (1092186161613389808600625) := rfl
  have hBridge2 : q11EdgeS004G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt4 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge8 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge10 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2963116945965461079601 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1 * 1092186161613389808600625 := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogP0 * (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2963116945965461079601 : Int) * 1092186161613389808600625 = (2963116945965461079601 : Int) * 1092186161613389808600625 := rfl
  have hBridge19 : (q11EdgeS004G011082P06LogP0 * (q11EdgeS004G011082P06LogY ^ 2)) = q11EdgeS004G011082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 0 q11EdgeS004G011082P06LogP0 q11EdgeS004G011082P06LogP1 q11EdgeS004G011082P06LogP0_exact hBridge19
theorem q11EdgeS004G011082P06LogP2_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P06LogP2 := by
  have hBridge1 : q11EdgeS004G011082P06LogP2 = N3.frac (8780062035467681195339548974114328458319201) (1192870611619789641880329859196361371220750390625) := rfl
  have hBridge2 : q11EdgeS004G011082P06LogP1 = N3.frac (2963116945965461079601) (1092186161613389808600625) := rfl
  have hBridge3 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt4 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge8 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge10 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge9.trans hBridge8
  have hInt11 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1192870611619789641880329859196361371220750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2963116945965461079601 : Int) * (2963116945965461079601 : Int) * (1192870611619789641880329859196361371220750390625 : Int) = (8780062035467681195339548974114328458319201 : Int) * 1092186161613389808600625 * 1092186161613389808600625 := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogP1 * (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (8780062035467681195339548974114328458319201) (1192870611619789641880329859196361371220750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1192870611619789641880329859196361371220750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192870611619789641880329859196361371220750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8780062035467681195339548974114328458319201 : Int) * 1192870611619789641880329859196361371220750390625 = (8780062035467681195339548974114328458319201 : Int) * 1192870611619789641880329859196361371220750390625 := rfl
  have hBridge19 : (q11EdgeS004G011082P06LogP1 * (q11EdgeS004G011082P06LogY ^ 2)) = q11EdgeS004G011082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 1 q11EdgeS004G011082P06LogP1 q11EdgeS004G011082P06LogP2 q11EdgeS004G011082P06LogP1_exact hBridge19
theorem q11EdgeS004G011082P06LogP3_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P06LogP3 := by
  have hBridge1 : q11EdgeS004G011082P06LogP3 = N3.frac (26016350603922285321494853633652140144462182258132918727327718801) (1302836774606434716739615538866844916165783510147496496935856953369140625) := rfl
  have hBridge2 : q11EdgeS004G011082P06LogP2 = N3.frac (8780062035467681195339548974114328458319201) (1192870611619789641880329859196361371220750390625) := rfl
  have hBridge3 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt4 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge8 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge10 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge9.trans hBridge8
  have hInt11 : (1192870611619789641880329859196361371220750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1302836774606434716739615538866844916165783510147496496935856953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8780062035467681195339548974114328458319201 : Int) * (2963116945965461079601 : Int) * (1302836774606434716739615538866844916165783510147496496935856953369140625 : Int) = (26016350603922285321494853633652140144462182258132918727327718801 : Int) * 1192870611619789641880329859196361371220750390625 * 1092186161613389808600625 := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogP2 * (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (26016350603922285321494853633652140144462182258132918727327718801) (1302836774606434716739615538866844916165783510147496496935856953369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1302836774606434716739615538866844916165783510147496496935856953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1302836774606434716739615538866844916165783510147496496935856953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26016350603922285321494853633652140144462182258132918727327718801 : Int) * 1302836774606434716739615538866844916165783510147496496935856953369140625 = (26016350603922285321494853633652140144462182258132918727327718801 : Int) * 1302836774606434716739615538866844916165783510147496496935856953369140625 := rfl
  have hBridge19 : (q11EdgeS004G011082P06LogP2 * (q11EdgeS004G011082P06LogY ^ 2)) = q11EdgeS004G011082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 2 q11EdgeS004G011082P06LogP2 q11EdgeS004G011082P06LogP3 q11EdgeS004G011082P06LogP2_exact hBridge19
theorem q11EdgeS004G011082P06LogP4_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P06LogP4 := by
  have hBridge1 : q11EdgeS004G011082P06LogP4 = N3.frac (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401) (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625) := rfl
  have hBridge2 : q11EdgeS004G011082P06LogP3 = N3.frac (26016350603922285321494853633652140144462182258132918727327718801) (1302836774606434716739615538866844916165783510147496496935856953369140625) := rfl
  have hBridge3 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt4 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge8 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge10 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge9.trans hBridge8
  have hInt11 : (1302836774606434716739615538866844916165783510147496496935856953369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26016350603922285321494853633652140144462182258132918727327718801 : Int) * (2963116945965461079601 : Int) * (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 : Int) = (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401 : Int) * 1302836774606434716739615538866844916165783510147496496935856953369140625 * 1092186161613389808600625 := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogP3 * (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401) (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401 : Int) * 1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 = (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401 : Int) * 1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 := rfl
  have hBridge19 : (q11EdgeS004G011082P06LogP3 * (q11EdgeS004G011082P06LogY ^ 2)) = q11EdgeS004G011082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 3 q11EdgeS004G011082P06LogP3 q11EdgeS004G011082P06LogP4 q11EdgeS004G011082P06LogP3_exact hBridge19
theorem q11EdgeS004G011082P06LogP5_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P06LogP5 := by
  have hBridge1 : q11EdgeS004G011082P06LogP5 = N3.frac (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001) (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625) := rfl
  have hBridge2 : q11EdgeS004G011082P06LogP4 = N3.frac (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401) (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625) := rfl
  have hBridge3 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt4 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge8 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge10 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge9.trans hBridge8
  have hInt11 : (1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77089489346660881040587111463763055457881913129108626127706033924481193280346005278401 : Int) * (2963116945965461079601 : Int) * (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 : Int) = (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001 : Int) * 1422940296066171018986659736224362652290556055229703513980334517863895683502551828711090087890625 * 1092186161613389808600625 := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogP4 * (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001) (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001 : Int) * 1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 = (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001 : Int) * 1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 := rfl
  have hBridge19 : (q11EdgeS004G011082P06LogP4 * (q11EdgeS004G011082P06LogY ^ 2)) = q11EdgeS004G011082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 4 q11EdgeS004G011082P06LogP4 q11EdgeS004G011082P06LogP5 q11EdgeS004G011082P06LogP4_exact hBridge19
theorem q11EdgeS004G011082P06LogP6_exact : (q11EdgeS004G011082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P06LogP6 := by
  have hBridge1 : q11EdgeS004G011082P06LogP6 = N3.frac (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601) (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625) := rfl
  have hBridge2 : q11EdgeS004G011082P06LogP5 = N3.frac (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001) (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625) := rfl
  have hBridge3 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hInt4 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge8 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge10 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge9.trans hBridge8
  have hInt11 : (1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228425172238914737390509905080759128024915433514304850059075993380432017753104927471753046515857674026998001 : Int) * (2963116945965461079601 : Int) * (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 : Int) = (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601 : Int) * 1554115700165531803050643319476294818319855230797266611064991851571217525841869078731156439845278935242157077789306640625 * 1092186161613389808600625 := rfl
  have hBridge15 : (q11EdgeS004G011082P06LogP5 * (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601) (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601 : Int) * 1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 = (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601 : Int) * 1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 := rfl
  have hBridge19 : (q11EdgeS004G011082P06LogP5 * (q11EdgeS004G011082P06LogY ^ 2)) = q11EdgeS004G011082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06LogY ^ 2) 5 q11EdgeS004G011082P06LogP5 q11EdgeS004G011082P06LogP6 q11EdgeS004G011082P06LogP5_exact hBridge19
def q11EdgeS004G011082P06LogPositive : QI := ⟨((647479974861 : Rat) / 1099511627776), ((647479974863 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082P06LogPositive_exact : logPos q11EdgeS004G011082P06LogArgument q11EdgeS004G011082P06LogK = q11EdgeS004G011082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P06LogArgument q11EdgeS004G011082P06LogK q11EdgeS004G011082P06LogDown q11EdgeS004G011082P06LogUp q11EdgeS004G011082P06LogY q11EdgeS004G011082P06LogH0 q11EdgeS004G011082P06LogP6 q11EdgeS004G011082P06LogPositive
    q11EdgeS004G011082P06LogDown_exact q11EdgeS004G011082P06LogUp_exact q11EdgeS004G011082P06LogY_exact q11EdgeS004G011082P06LogH0_exact q11EdgeS004G011082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P06LogDown = N3.frac (495321294087) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082P06LogUp = N3.frac (990642588175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P06LogY = N3.frac (-54434519801) (1045077107975) := rfl
  have hBridge7 : q11EdgeS004G011082P06LogH0 = N3.frac (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188) (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125) := rfl
  have hBridge8 : q11EdgeS004G011082P06LogP6 = N3.frac (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601) (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (495321294087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495321294086 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045077107975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045077107974 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54434519801 : Int) * 1 < (0 : Int) * 1045077107975 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54434519800 rfl
  have hBridge16 : q11EdgeS004G011082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082P06LogY) = N3.frac (54434519801) (1045077107975) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54434519801) (1045077107975))
  have hInt18 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54434519801 : Int) * (1077977742931796198416326197845248274973881616965631726379129197699476315838342644351292588648268532331819484856876459872188 : Int) * (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) = (-58679200792658147955190033258282210757826851636545577746058522345309387161832792588963137216718721247581636450799261305923399615194588 : Int) * 1045077107975 * 1077002180214713539514095820397072309095659674942505761468039353138853745408415271560691412812778302122814854907989501953125 := rfl
  have hBridge22 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0) = N3.frac (-58679200792658147955190033258282210757826851636545577746058522345309387161832792588963137216718721247581636450799261305923399615194588) (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-58679200792658147955190033258282210757826851636545577746058522345309387161832792588963137216718721247581636450799261305923399615194588 : Int) * (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) = (-117358401585316295910380066516564421515653703273091155492117044690618774323665585177926274433437442495163272901598522611846799230389176 : Int) * 1 * 1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) = N3.frac (-117358401585316295910380066516564421515653703273091155492117044690618774323665585177926274433437442495163272901598522611846799230389176) (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1773896807840826761738968529562938546101483683704239387869174621925943542419640964794727402991202193451212219959865073809701292733358259437978267669677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54434519801 : Int) * (676850498746207460169871978600770060205205046073827830373180025043331880422339462322246942533222584838944885776793172266528877601 : Int) * (1773896807840826761738968529562938546101483683704239387869174621925943542419640964794727402991202193451212219959865073809701292733358259437978267669677734375 : Int) = (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * 1045077107975 * 1697383661266897976365052078982161427342294937521296047092447673347424173272893629516330142147856181923859176626383010606869850218296051025390625 := rfl
  have hBridge32 : ((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) = N3.frac (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401) (1773896807840826761738968529562938546101483683704239387869174621925943542419640964794727402991202193451212219959865073809701292733358259437978267669677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045077107975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54434519801 : Int) * (-54434519801 : Int) * (1092186161613389808600625 : Int) = (2963116945965461079601 : Int) * 1045077107975 * 1045077107975 := rfl
  have hBridge37 : (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) = N3.frac (2963116945965461079601) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082P06LogY ^ 2) = (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogY) := pow_two q11EdgeS004G011082P06LogY
  have hBridge39 : (q11EdgeS004G011082P06LogY ^ 2) = N3.frac (2963116945965461079601) (1092186161613389808600625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1092186161613389808600625 - (2963116945965461079601 : Int) * 1) * (1092186161613389808600625 : Int) = (1089223044667424347521024 : Int) * 1 * 1092186161613389808600625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2)) = N3.frac (1089223044667424347521024) (1092186161613389808600625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1773896807840826761738968529562938546101483683704239387869174621925943542419640964794727402991202193451212219959865073809701292733358259437978267669677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1092186161613389808600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1769084199993880066759184320086981053903842909390809072865197733665488402956187603566505708174153167498377529701541913188816839785840640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1089223044667424347521024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * 1092186161613389808600625 * (1769084199993880066759184320086981053903842909390809072865197733665488402956187603566505708174153167498377529701541913188816839785840640000000000000000000000 : Int) = (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * 1773896807840826761738968529562938546101483683704239387869174621925943542419640964794727402991202193451212219959865073809701292733358259437978267669677734375 * (1089223044667424347521024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))) = N3.frac (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401) (1769084199993880066759184320086981053903842909390809072865197733665488402956187603566505708174153167498377529701541913188816839785840640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1769084199993880066759184320086981053903842909390809072865197733665488402956187603566505708174153167498377529701541913188816839785840640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * (884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 : Int) = (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * 1 * 1769084199993880066759184320086981053903842909390809072865197733665488402956187603566505708174153167498377529701541913188816839785840640000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2)))) = N3.frac (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401) (884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G011082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G011082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990642588175 : Int) * 549755813888 - (495321294087 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G011082P06LogUp - q11EdgeS004G011082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990642588174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (495321294087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (990642588174 : Int) = (1 : Int) * 1099511627776 * (495321294087 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082P06LogUp - q11EdgeS004G011082P06LogDown) / q11EdgeS004G011082P06LogDown) = N3.frac (1) (990642588174) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-117358401585316295910380066516564421515653703273091155492117044690618774323665585177926274433437442495163272901598522611846799230389176 : Int) * 884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 - (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * 1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875) * (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 : Int) = (-473442501822446471127137574954461298080642618927647158939953948402317213653862225866704413233306404992985927055715635223164309517335758067747992523922341163 : Int) * 1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 * 884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) = N3.frac (-473442501822446471127137574954461298080642618927647158939953948402317213653862225866704413233306404992985927055715635223164309517335758067747992523922341163) (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-473442501822446471127137574954461298080642618927647158939953948402317213653862225866704413233306404992985927055715635223164309517335758067747992523922341163 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000) * (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 : Int) = (2673895860034741451098303639123550807348281982270372685520465371917201996432122790782372069504674498671325820958654806175133222459202743177024497305394479829 : Int) * 4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogK : Rat) * L2.lo)) = N3.frac (2673895860034741451098303639123550807348281982270372685520465371917201996432122790782372069504674498671325820958654806175133222459202743177024497305394479829) (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-117358401585316295910380066516564421515653703273091155492117044690618774323665585177926274433437442495163272901598522611846799230389176 : Int) * 884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 + (36844031876317155664270815042778666116088196203770898340313737292558925127864401704524044636136413894755947780764531202023970237309939877401 : Int) * 1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875) * (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) = (-7101637527336691392926154671474947173504122696000125506517093845316413796492390333926096507381733578191914940827994735931506405022231259324803342128093997691 : Int) * 1125550323781562590418467146727607344946647300713742495594793757571843010857923567230471646393795208107342151833610903422832489013671875 * 884542099996940033379592160043490526951921454695404536432598866832744201478093801783252854087076583749188764850770956594408419892920320000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) = N3.frac (-7101637527336691392926154671474947173504122696000125506517093845316413796492390333926096507381733578191914940827994735931506405022231259324803342128093997691) (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990642588174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7101637527336691392926154671474947173504122696000125506517093845316413796492390333926096507381733578191914940827994735931506405022231259324803342128093997691 : Int) * 990642588174 + (1 : Int) * 68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000) * (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) = (-7101637527267938300223661908827845173864719930249010967545898090986172896842455854252056263844346441965545138073967378070420179048327899324803342128093997691 : Int) * 68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 * 990642588174 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogUp - q11EdgeS004G011082P06LogDown) / q11EdgeS004G011082P06LogDown)) = N3.frac (-7101637527267938300223661908827845173864719930249010967545898090986172896842455854252056263844346441965545138073967378070420179048327899324803342128093997691) (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7101637527267938300223661908827845173864719930249010967545898090986172896842455854252056263844346441965545138073967378070420179048327899324803342128093997691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000) * (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Int) = (40108437900589880533226066044042100790139377684044635469935689665818161403752629508230212280739180335736441551906294139852730335493258983004553453643413181829 : Int) * 68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogUp - q11EdgeS004G011082P06LogDown) / q11EdgeS004G011082P06LogDown)) + ((q11EdgeS004G011082P06LogK : Rat) * L2.hi)) = N3.frac (40108437900589880533226066044042100790139377684044635469935689665818161403752629508230212280739180335736441551906294139852730335493258983004553453643413181829) (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (647479974861 : Int) * 4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 ≤ (2673895860034741451098303639123550807348281982270372685520465371917201996432122790782372069504674498671325820958654806175133222459202743177024497305394479829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129647728742929614027892869270206081770434665205799193210853367124512374688698040680650647159489298743209852861878414542453560330828420482410302588588130304 rfl
  have hInt115 : (2673895860034741451098303639123550807348281982270372685520465371917201996432122790782372069504674498671325820958654806175133222459202743177024497305394479829 : Int) * 1099511627776 < ((647479974861 : Int)+1) * 4540649446650958838015239754889918038353196800769743287020674183074753567587548182487364650980326463245835659567290910517963222116990976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4411001717908029223987346885619711956582762135563944093809820815950241192898850141806714003820837164502625806705412495975509661786162555517589697411411869695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogK : Rat) * L2.lo))) = N3.frac (647479974861) 1099511627776 := root129_rdn_cert (647479974861 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((647479974863 : Int)-1) * 68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 < (40108437900589880533226066044042100790139377684044635469935689665818161403752629508230212280739180335736441551906294139852730335493258983004553453643413181829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9436037786204231642203550688279680703583083034446290527900724737093097717461300997023932261079437716182437435146547259920178825058207355471785413339254882303 rfl
  have hInt119 : (40108437900589880533226066044042100790139377684044635469935689665818161403752629508230212280739180335736441551906294139852730335493258983004553453643413181829 : Int) * 1099511627776 ≤ (647479974863 : Int) * 68109741699764382570228596323348770575297952011546149305310112746121303513813222737310469764704896948687534893509363657769448331754864640000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58673703913560150928025045635069089871714868977099858777409388009028205796351921740286537503625459232505097458362816397849269506696657284528214586660745117696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogUp - q11EdgeS004G011082P06LogDown) / q11EdgeS004G011082P06LogDown)) + ((q11EdgeS004G011082P06LogK : Rat) * L2.hi))) = N3.frac (647479974863) 1099511627776 := root129_rup_cert (647479974863 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082P06LogPositive.lo = N3.frac (647479974861) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G011082P06LogPositive.hi = N3.frac (647479974863) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (647479974861 : Int) * 1099511627776 = (647479974861 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogK : Rat) * L2.lo))) = q11EdgeS004G011082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (647479974863 : Int) * 1099511627776 = (647479974863 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082P06LogY * q11EdgeS004G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P06LogY) * q11EdgeS004G011082P06LogP6) / ((1 : Rat) - (q11EdgeS004G011082P06LogY ^ 2))))) + ((q11EdgeS004G011082P06LogUp - q11EdgeS004G011082P06LogDown) / q11EdgeS004G011082P06LogDown)) + ((q11EdgeS004G011082P06LogK : Rat) * L2.hi))) = q11EdgeS004G011082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082P06LogValue : QI := ⟨((647479974861 : Rat) / 1099511627776), ((647479974863 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082P06LogValue_exact : logI q11EdgeS004G011082P06LogArgument = q11EdgeS004G011082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P06LogArgument q11EdgeS004G011082P06LogK q11EdgeS004G011082P06LogPositive q11EdgeS004G011082P06LogValue q11EdgeS004G011082P06LogK_exact q11EdgeS004G011082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P06LogArgument = N3.frac (55195559423664917464697612944151295852037281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (55195559423664917464697612944151295852037281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55195559423664917464697612944151295852037280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P06LogPositive.lo = N3.frac (647479974861) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082P06LogPositive.hi = N3.frac (647479974863) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082P06LogValue.lo = N3.frac (647479974861) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082P06LogValue.hi = N3.frac (647479974863) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (647479974861 : Int) * 1099511627776 = (647479974861 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082P06LogPositive.lo = q11EdgeS004G011082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (647479974863 : Int) * 1099511627776 = (647479974863 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082P06LogPositive.hi = q11EdgeS004G011082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P06AtanMagnitude : Rat := ((2139072230527756571803 : Rat) / 1247882177350000000000)
def q11EdgeS004G011082P06AtanReduced : Rat := ((1247882177350000000000 : Rat) / 2139072230527756571803)
def q11EdgeS004G011082P06AtanRatio : Rat := ((356692124172243428197 : Rat) / 5526026638405513143606)
def q11EdgeS004G011082P06AtanDown : Rat := ((2217840931 : Rat) / 34359738368)
def q11EdgeS004G011082P06AtanUp : Rat := ((70970909793 : Rat) / 1099511627776)
def q11EdgeS004G011082P06AtanIndex : Nat := 2
theorem q11EdgeS004G011082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P06AtanArgument = q11EdgeS004G011082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P06AtanArgument = N3.frac (2139072230527756571803) (1247882177350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (0 : Int) * 1247882177350000000000 ≤ (2139072230527756571803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2139072230527756571803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P06AtanMagnitude = N3.frac (2139072230527756571803) (1247882177350000000000) := rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2139072230527756571803 : Int) * 1247882177350000000000 = (2139072230527756571803 : Int) * 1247882177350000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P06AtanArgument = q11EdgeS004G011082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P06AtanMagnitude = q11EdgeS004G011082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P06AtanMagnitude = N3.frac (2139072230527756571803) (1247882177350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt5 : (1 : Int) * 1247882177350000000000 < (2139072230527756571803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891190053177756571802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1247882177350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1247882177350000000000 * (2139072230527756571803 : Int) = (1247882177350000000000 : Int) * 1 * (2139072230527756571803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P06AtanMagnitude) = N3.frac (1247882177350000000000) (2139072230527756571803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P06AtanReduced = N3.frac (1247882177350000000000) (2139072230527756571803) := rfl
  have hInt14 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1247882177350000000000 : Int) * 2139072230527756571803 = (1247882177350000000000 : Int) * 2139072230527756571803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P06AtanMagnitude) = q11EdgeS004G011082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P06AtanIndex_exact : atIdx q11EdgeS004G011082P06AtanReduced = q11EdgeS004G011082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P06AtanReduced = N3.frac (1247882177350000000000) (2139072230527756571803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2139072230527756571803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139072230527756571802 rfl
  have hInt12 : (1 : Int) * 2139072230527756571803 ≤ (1247882177350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7843985188272243428197 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2139072230527756571803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139072230527756571802 rfl
  have hInt24 : (3 : Int) * 2139072230527756571803 ≤ (1247882177350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3565840727216730284591 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2139072230527756571803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139072230527756571802 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1247882177350000000000 : Int) * 8 < (5 : Int) * 2139072230527756571803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712303733838782859014 rfl
  have hBridge37 : q11EdgeS004G011082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G011082P06AtanIndex]
theorem q11EdgeS004G011082P06AtanRatio_exact : (q11EdgeS004G011082P06AtanReduced - (q11EdgeS004G011082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P06AtanReduced * ((q11EdgeS004G011082P06AtanIndex : Rat) / 4)) = q11EdgeS004G011082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P06AtanReduced = N3.frac (1247882177350000000000) (2139072230527756571803) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G011082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4278144461055513143606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1247882177350000000000 : Int) * 2 - (1 : Int) * 2139072230527756571803) * (4278144461055513143606 : Int) = (356692124172243428197 : Int) * 2139072230527756571803 * 2 := rfl
  have hBridge16 : (q11EdgeS004G011082P06AtanReduced - ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (356692124172243428197) (4278144461055513143606) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247882177350000000000 : Int) * (1 : Int) * (2139072230527756571803 : Int) = (623941088675000000000 : Int) * 2139072230527756571803 * 2 := rfl
  have hBridge22 : (q11EdgeS004G011082P06AtanReduced * ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (623941088675000000000) (2139072230527756571803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2139072230527756571803 + (623941088675000000000 : Int) * 1) * (2139072230527756571803 : Int) = (2763013319202756571803 : Int) * 1 * 2139072230527756571803 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P06AtanReduced * ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2763013319202756571803) (2139072230527756571803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4278144461055513143606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2139072230527756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5526026638405513143606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2763013319202756571803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (356692124172243428197 : Int) * 2139072230527756571803 * (5526026638405513143606 : Int) = (356692124172243428197 : Int) * 4278144461055513143606 * (2763013319202756571803 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P06AtanReduced - ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P06AtanReduced * ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (356692124172243428197) (5526026638405513143606) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P06AtanRatio = N3.frac (356692124172243428197) (5526026638405513143606) := rfl
  have hInt35 : (5526026638405513143606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5526026638405513143606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (356692124172243428197 : Int) * 5526026638405513143606 = (356692124172243428197 : Int) * 5526026638405513143606 := rfl
  have hBridge38 : ((q11EdgeS004G011082P06AtanReduced - ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P06AtanReduced * ((q11EdgeS004G011082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P06AtanDown_exact : rdn q11EdgeS004G011082P06AtanRatio = q11EdgeS004G011082P06AtanDown := by
  have hBridge1 : q11EdgeS004G011082P06AtanRatio = N3.frac (356692124172243428197) (5526026638405513143606) := rfl
  have hInt2 : 0 < (5526026638405513143606 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70970909792 : Int) * 5526026638405513143606 ≤ (356692124172243428197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035812304270279209920 rfl
  have hInt4 : (356692124172243428197 : Int) * 1099511627776 < ((70970909792 : Int)+1) * 5526026638405513143606 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4490214334135233933685 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P06AtanRatio) = N3.frac (70970909792) 1099511627776 := root129_rdn_cert (70970909792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70970909792 : Int) * 34359738368 = (2217840931 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P06AtanRatio) = q11EdgeS004G011082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P06AtanUp_exact : rup q11EdgeS004G011082P06AtanRatio = q11EdgeS004G011082P06AtanUp := by
  have hBridge1 : q11EdgeS004G011082P06AtanRatio = N3.frac (356692124172243428197) (5526026638405513143606) := rfl
  have hInt2 : 0 < (5526026638405513143606 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70970909793 : Int)-1) * 5526026638405513143606 < (356692124172243428197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035812304270279209919 rfl
  have hInt4 : (356692124172243428197 : Int) * 1099511627776 ≤ (70970909793 : Int) * 5526026638405513143606 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4490214334135233933686 rfl
  have hBridge5 : (rup q11EdgeS004G011082P06AtanRatio) = N3.frac (70970909793) 1099511627776 := root129_rup_cert (70970909793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P06AtanUp = N3.frac (70970909793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70970909793 : Int) * 1099511627776 = (70970909793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P06AtanRatio) = q11EdgeS004G011082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P06AtanH0 : Rat := ((7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS004G011082P06AtanH1 : Rat := ((2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS004G011082P06AtanH2 : Rat := ((1136951980977725606474694700061754850123701920628557559422710219837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS004G011082P06AtanH3 : Rat := ((137540237271541341034204462838432258997150319 : Rat) / (693 * 2 ^ 140))
def q11EdgeS004G011082P06AtanH4 : Rat := ((12942238462334553816815 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G011082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P06AtanP1 : Rat := ((4918818395218946761 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G011082P06AtanP2 : Rat := ((24194774405144294736112874874152391121 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G011082P06AtanP3 : Rat := ((119009701412196307066425724797415355163303419451348109081 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G011082P06AtanP4 : Rat := ((585387108515825461201180849363089621724186561748361796245186410561759636641 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G011082P06AtanP5 : Rat := ((2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G011082P06AtanP6 : Rat := ((14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G011082P06AtanH6_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 6 0 = q11EdgeS004G011082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P06AtanH5_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 5 1 = q11EdgeS004G011082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4918818395218946761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH6)) = q11EdgeS004G011082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P06AtanDown ^ 2) 5 0 q11EdgeS004G011082P06AtanH6 q11EdgeS004G011082P06AtanH5 q11EdgeS004G011082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_48243c9ddce7c088 : q11EdgeS004G011082P06AtanH4 = N3.frac (12942238462334553816815) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanH4_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 4 2 = q11EdgeS004G011082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH4 = N3.frac (12942238462334553816815) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_48243c9ddce7c088
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4918818395218946761 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-4918818395218946761 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH5) = N3.frac (-4918818395218946761) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-4918818395218946761 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12942238462334553816815 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH5)) = N3.frac (12942238462334553816815) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12942238462334553816815 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12942238462334553816815 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH5)) = q11EdgeS004G011082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P06AtanDown ^ 2) 4 1 q11EdgeS004G011082P06AtanH5 q11EdgeS004G011082P06AtanH4 q11EdgeS004G011082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d49bb635f689815 : q11EdgeS004G011082P06AtanH3 = N3.frac (137540237271541341034204462838432258997150319) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanH3_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 3 3 = q11EdgeS004G011082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH3 = N3.frac (137540237271541341034204462838432258997150319) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4d49bb635f689815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P06AtanH4 = N3.frac (12942238462334553816815) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_48243c9ddce7c088
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4918818395218946761 : Int) * (12942238462334553816815 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-63660520623841379149684853368496831586215 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH4) = N3.frac (-63660520623841379149684853368496831586215) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-63660520623841379149684853368496831586215 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137540237271541341034204462838432258997150319 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH4)) = N3.frac (137540237271541341034204462838432258997150319) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137540237271541341034204462838432258997150319 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137540237271541341034204462838432258997150319 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH4)) = q11EdgeS004G011082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P06AtanDown ^ 2) 3 2 q11EdgeS004G011082P06AtanH4 q11EdgeS004G011082P06AtanH3 q11EdgeS004G011082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04c31250ec2a3f4b : q11EdgeS004G011082P06AtanH2 = N3.frac (1136951980977725606474694700061754850123701920628557559422710219837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanH2_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 2 4 = q11EdgeS004G011082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH2 = N3.frac (1136951980977725606474694700061754850123701920628557559422710219837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_04c31250ec2a3f4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P06AtanH3 = N3.frac (137540237271541341034204462838432258997150319) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4d49bb635f689815
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4918818395218946761 : Int) * (137540237271541341034204462838432258997150319 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-676535449174036147739788690097809965866806851102657175575166759 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH3) = N3.frac (-676535449174036147739788690097809965866806851102657175575166759) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-676535449174036147739788690097809965866806851102657175575166759 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1136951980977725606474694700061754850123701920628557559422710219837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH3)) = N3.frac (1136951980977725606474694700061754850123701920628557559422710219837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1136951980977725606474694700061754850123701920628557559422710219837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1136951980977725606474694700061754850123701920628557559422710219837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH3)) = q11EdgeS004G011082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P06AtanDown ^ 2) 2 3 q11EdgeS004G011082P06AtanH3 q11EdgeS004G011082P06AtanH2 q11EdgeS004G011082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02926f3427323b07 : q11EdgeS004G011082P06AtanH1 = N3.frac (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanH1_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 1 5 = q11EdgeS004G011082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH1 = N3.frac (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_02926f3427323b07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P06AtanH2 = N3.frac (1136951980977725606474694700061754850123701920628557559422710219837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_04c31250ec2a3f4b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4918818395218946761 : Int) * (1136951980977725606474694700061754850123701920628557559422710219837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-5592460318513858752037866027357162425811320757095203870455834371826396934089909097957 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH2) = N3.frac (-5592460318513858752037866027357162425811320757095203870455834371826396934089909097957) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-5592460318513858752037866027357162425811320757095203870455834371826396934089909097957 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH2)) = N3.frac (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH2)) = q11EdgeS004G011082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P06AtanDown ^ 2) 1 4 q11EdgeS004G011082P06AtanH2 q11EdgeS004G011082P06AtanH1 q11EdgeS004G011082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_30f0e1c8da979f46 : q11EdgeS004G011082P06AtanH0 = N3.frac (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanH0_exact : hsum (-q11EdgeS004G011082P06AtanDown ^ 2) 0 6 = q11EdgeS004G011082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge8 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (-4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P06AtanH0 = N3.frac (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_30f0e1c8da979f46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P06AtanH1 = N3.frac (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_02926f3427323b07
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4918818395218946761 : Int) * (2238190110202203218159940636353807174746168578348125943175387498876608052477925906295323 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-11009250686059718834144319503885007841706378389878995210457117646405622671532471751089040976047935480298803 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH1) = N3.frac (-11009250686059718834144319503885007841706378389878995210457117646405622671532471751089040976047935480298803) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-11009250686059718834144319503885007841706378389878995210457117646405622671532471751089040976047935480298803 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH1)) = N3.frac (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P06AtanDown ^ 2)) * q11EdgeS004G011082P06AtanH1)) = q11EdgeS004G011082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P06AtanDown ^ 2) 0 5 q11EdgeS004G011082P06AtanH1 q11EdgeS004G011082P06AtanH0 q11EdgeS004G011082P06AtanH1_exact hBridge33
theorem q11EdgeS004G011082P06AtanP0_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab0341ffb818ec1e : q11EdgeS004G011082P06AtanP1 = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanP1_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP1 = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ab0341ffb818ec1e
  have hBridge2 : q11EdgeS004G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge10 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4918818395218946761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06AtanP0 * (q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4918818395218946761 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (4918818395218946761 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P06AtanP0 * (q11EdgeS004G011082P06AtanDown ^ 2)) = q11EdgeS004G011082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06AtanDown ^ 2) 0 q11EdgeS004G011082P06AtanP0 q11EdgeS004G011082P06AtanP1 q11EdgeS004G011082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6fe41765b82b0b3 : q11EdgeS004G011082P06AtanP2 = N3.frac (24194774405144294736112874874152391121) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanP2_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP2 = N3.frac (24194774405144294736112874874152391121) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b6fe41765b82b0b3
  have hBridge2 : q11EdgeS004G011082P06AtanP1 = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ab0341ffb818ec1e
  have hBridge3 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge10 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4918818395218946761 : Int) * (4918818395218946761 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (24194774405144294736112874874152391121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06AtanP1 * (q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (24194774405144294736112874874152391121) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24194774405144294736112874874152391121 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (24194774405144294736112874874152391121 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P06AtanP1 * (q11EdgeS004G011082P06AtanDown ^ 2)) = q11EdgeS004G011082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06AtanDown ^ 2) 1 q11EdgeS004G011082P06AtanP1 q11EdgeS004G011082P06AtanP2 q11EdgeS004G011082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7079cc7ff32c5516 : q11EdgeS004G011082P06AtanP3 = N3.frac (119009701412196307066425724797415355163303419451348109081) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanP3_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP3 = N3.frac (119009701412196307066425724797415355163303419451348109081) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7079cc7ff32c5516
  have hBridge2 : q11EdgeS004G011082P06AtanP2 = N3.frac (24194774405144294736112874874152391121) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b6fe41765b82b0b3
  have hBridge3 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge10 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24194774405144294736112874874152391121 : Int) * (4918818395218946761 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (119009701412196307066425724797415355163303419451348109081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06AtanP2 * (q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (119009701412196307066425724797415355163303419451348109081) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119009701412196307066425724797415355163303419451348109081 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (119009701412196307066425724797415355163303419451348109081 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P06AtanP2 * (q11EdgeS004G011082P06AtanDown ^ 2)) = q11EdgeS004G011082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06AtanDown ^ 2) 2 q11EdgeS004G011082P06AtanP2 q11EdgeS004G011082P06AtanP3 q11EdgeS004G011082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e90465e987ed238e : q11EdgeS004G011082P06AtanP4 = N3.frac (585387108515825461201180849363089621724186561748361796245186410561759636641) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanP4_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP4 = N3.frac (585387108515825461201180849363089621724186561748361796245186410561759636641) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e90465e987ed238e
  have hBridge2 : q11EdgeS004G011082P06AtanP3 = N3.frac (119009701412196307066425724797415355163303419451348109081) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7079cc7ff32c5516
  have hBridge3 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge10 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119009701412196307066425724797415355163303419451348109081 : Int) * (4918818395218946761 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (585387108515825461201180849363089621724186561748361796245186410561759636641 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06AtanP3 * (q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (585387108515825461201180849363089621724186561748361796245186410561759636641) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585387108515825461201180849363089621724186561748361796245186410561759636641 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (585387108515825461201180849363089621724186561748361796245186410561759636641 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P06AtanP3 * (q11EdgeS004G011082P06AtanDown ^ 2)) = q11EdgeS004G011082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06AtanDown ^ 2) 3 q11EdgeS004G011082P06AtanP3 q11EdgeS004G011082P06AtanP4 q11EdgeS004G011082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cbab277d5201f94e : q11EdgeS004G011082P06AtanP5 = N3.frac (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanP5_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP5 = N3.frac (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_cbab277d5201f94e
  have hBridge2 : q11EdgeS004G011082P06AtanP4 = N3.frac (585387108515825461201180849363089621724186561748361796245186410561759636641) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e90465e987ed238e
  have hBridge3 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge10 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585387108515825461201180849363089621724186561748361796245186410561759636641 : Int) * (4918818395218946761 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06AtanP4 * (q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P06AtanP4 * (q11EdgeS004G011082P06AtanDown ^ 2)) = q11EdgeS004G011082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06AtanDown ^ 2) 4 q11EdgeS004G011082P06AtanP4 q11EdgeS004G011082P06AtanP5 q11EdgeS004G011082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a2aaa291eb3f122 : q11EdgeS004G011082P06AtanP6 = N3.frac (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanP6_exact : (q11EdgeS004G011082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P06AtanP6 = N3.frac (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_8a2aaa291eb3f122
  have hBridge2 : q11EdgeS004G011082P06AtanP5 = N3.frac (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_cbab277d5201f94e
  have hBridge3 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2217840931 : Int) * (2217840931 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4918818395218946761 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P06AtanDown ^ 2) = (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanDown) := pow_two q11EdgeS004G011082P06AtanDown
  have hBridge10 : (q11EdgeS004G011082P06AtanDown ^ 2) = N3.frac (4918818395218946761) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2879412877691672038506422659540218981713797861968871247540595158819231110711980274098083869801 : Int) * (4918818395218946761 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P06AtanP5 * (q11EdgeS004G011082P06AtanDown ^ 2)) = N3.frac (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P06AtanP5 * (q11EdgeS004G011082P06AtanDown ^ 2)) = q11EdgeS004G011082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P06AtanDown ^ 2) 5 q11EdgeS004G011082P06AtanP5 q11EdgeS004G011082P06AtanP6 q11EdgeS004G011082P06AtanP5_exact hBridge19
def q11EdgeS004G011082P06AtanSeries : QI := ⟨((270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589 : Rat) / (45045 * 2 ^ 455)), ((270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS004G011082P06AtanShifted : QI := ⟨((211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509 : Rat) / (4295825958251953125 * 2 ^ 455)), ((42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS004G011082P06AtanPositive : QI := ⟨((83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193 : Rat) / (859165191650390625 * 2 ^ 455)), ((416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G011082P06AtanValue : QI := ⟨((1146450297863 : Rat) / 1099511627776), ((1146450297865 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6ab7dd00bab90cc9 : q11EdgeS004G011082P06AtanSeries.lo = N3.frac (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c0c3de0b1721122 : q11EdgeS004G011082P06AtanSeries.hi = N3.frac (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanSeries_exact : atser q11EdgeS004G011082P06AtanRatio = q11EdgeS004G011082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P06AtanRatio q11EdgeS004G011082P06AtanDown q11EdgeS004G011082P06AtanUp q11EdgeS004G011082P06AtanH0 q11EdgeS004G011082P06AtanP6 q11EdgeS004G011082P06AtanSeries
    q11EdgeS004G011082P06AtanDown_exact q11EdgeS004G011082P06AtanUp_exact q11EdgeS004G011082P06AtanH0_exact q11EdgeS004G011082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P06AtanDown = N3.frac (2217840931) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G011082P06AtanUp = N3.frac (70970909793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P06AtanH0 = N3.frac (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_30f0e1c8da979f46
  have hBridge7 : q11EdgeS004G011082P06AtanP6 = N3.frac (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_8a2aaa291eb3f122
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2217840931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217840931 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2217840931 : Int) * (7935963453719538068897350082717846242018391309078215098540288210829282142975067388211525245550537568431473357 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (17600704574579315723613241050887875119712920300048337325964849546513939390037498566058787575521807848320535079790575367 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanH0) = N3.frac (17600704574579315723613241050887875119712920300048337325964849546513939390037498566058787575521807848320535079790575367) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2217840931 : Int) * (14163309030220119684464820852896499888585334244041109080676087418923022993162121355311617457939611448994274664561 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) = N3.frac (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) / (13 : Rat)) = N3.frac (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((17600704574579315723613241050887875119712920300048337325964849546513939390037498566058787575521807848320535079790575367 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanH0) - ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) / (13 : Rat))) = N3.frac (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((17600704574579315723613241050887875119712920300048337325964849546513939390037498566058787575521807848320535079790575367 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (31411966485624097375924884517136187359541493972750314565759207830621624332489085860599299458032641197815721135719680946291 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (270130176413122453365066425288550362580312730559876405615816031905035167227959570362484171346623587020414615411826554156025596983569381934219 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanH0) + ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) / (13 : Rat))) = N3.frac (270130176413122453365066425288550362580312730559876405615816031905035167227959570362484171346623587020414615411826554156025596983569381934219) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((70970909793 : Int) * 34359738368 - (2217840931 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS004G011082P06AtanUp - q11EdgeS004G011082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((270130176413122453365066425288550362580312730559876405615816031905035167227959570362484171346623587020414615411826554156025596983569381934219 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanH0) + ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P06AtanUp - q11EdgeS004G011082P06AtanDown)) = N3.frac (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082P06AtanSeries.lo = N3.frac (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6ab7dd00bab90cc9
  have hBridge52 : q11EdgeS004G011082P06AtanSeries.hi = N3.frac (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6c0c3de0b1721122
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanH0) - ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) / (13 : Rat))) = q11EdgeS004G011082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanH0) + ((q11EdgeS004G011082P06AtanDown * q11EdgeS004G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P06AtanUp - q11EdgeS004G011082P06AtanDown)) = q11EdgeS004G011082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4fa573a6a0ed29e0 : q11EdgeS004G011082P06AtanShifted.lo = N3.frac (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f409ffc14a1a3be9 : q11EdgeS004G011082P06AtanShifted.hi = N3.frac (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanShifted_exact : atanS q11EdgeS004G011082P06AtanReduced = q11EdgeS004G011082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P06AtanReduced q11EdgeS004G011082P06AtanRatio q11EdgeS004G011082P06AtanIndex q11EdgeS004G011082P06AtanSeries q11EdgeS004G011082P06AtanShifted
    q11EdgeS004G011082P06AtanIndex_exact q11EdgeS004G011082P06AtanRatio_exact q11EdgeS004G011082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P06AtanSeries.lo = N3.frac (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6ab7dd00bab90cc9
  have hBridge9 : q11EdgeS004G011082P06AtanSeries.hi = N3.frac (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6c0c3de0b1721122
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (270130176413122235680138679913555547420863026806098003993262800745355226516649304154627547197258573067269371245623053293078126446180424137589 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G011082P06AtanSeries.lo) = N3.frac (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (270130176416933943427678489050443357786755760510477428200664165987937823865800928297362845851928629962399508212589401662670995661945729008779 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G011082P06AtanSeries.hi) = N3.frac (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P06AtanShifted.lo = N3.frac (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4fa573a6a0ed29e0
  have hBridge21 : q11EdgeS004G011082P06AtanShifted.hi = N3.frac (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f409ffc14a1a3be9
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G011082P06AtanSeries.lo) = q11EdgeS004G011082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G011082P06AtanSeries.hi) = q11EdgeS004G011082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1f916696431ae9db : q11EdgeS004G011082P06AtanPositive.lo = N3.frac (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb5226c25d297195 : q11EdgeS004G011082P06AtanPositive.hi = N3.frac (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P06AtanPositive_exact : atanP q11EdgeS004G011082P06AtanMagnitude = q11EdgeS004G011082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P06AtanMagnitude q11EdgeS004G011082P06AtanReduced q11EdgeS004G011082P06AtanShifted q11EdgeS004G011082P06AtanPositive
    q11EdgeS004G011082P06AtanReduced_exact q11EdgeS004G011082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P06AtanMagnitude = N3.frac (2139072230527756571803) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (1 : Int) * 1247882177350000000000 < (2139072230527756571803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891190053177756571802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P06AtanShifted.lo = N3.frac (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4fa573a6a0ed29e0
  have hBridge24 : q11EdgeS004G011082P06AtanShifted.hi = N3.frac (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f409ffc14a1a3be9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) - (42212948044689786613114176733969109655762420582881437147328758726742520474101878167161643437537841388659151145977660030094557852822103473105527266855882783 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P06AtanShifted.hi) = N3.frac (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (211064740223085420287123676526073189503563918429644253414008503825975336943072540376369601251743432664127878887434368553205591528100743143223096037277937509 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P06AtanShifted.lo) = N3.frac (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P06AtanPositive.lo = N3.frac (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1f916696431ae9db
  have hBridge46 : q11EdgeS004G011082P06AtanPositive.hi = N3.frac (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fb5226c25d297195
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P06AtanShifted.hi) = q11EdgeS004G011082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P06AtanShifted.lo) = q11EdgeS004G011082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P06AtanValue_exact : atanI q11EdgeS004G011082P06AtanArgument = q11EdgeS004G011082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P06AtanArgument q11EdgeS004G011082P06AtanMagnitude q11EdgeS004G011082P06AtanPositive q11EdgeS004G011082P06AtanValue
    q11EdgeS004G011082P06AtanMagnitude_exact q11EdgeS004G011082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P06AtanArgument = N3.frac (2139072230527756571803) (1247882177350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247882177350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247882177349999999999 rfl
  have hInt7 : (0 : Int) * 1247882177350000000000 ≤ (2139072230527756571803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2139072230527756571803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P06AtanPositive.lo = N3.frac (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1f916696431ae9db
  have hBridge10 : q11EdgeS004G011082P06AtanPositive.hi = N3.frac (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fb5226c25d297195
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1146450297863 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26333719458038700722262359041710063092195207579499484186400155167139580601622981681150529186487828082190553826862483989811862504204570408170242973020192768 rfl
  have hInt13 : (83345106460279859718980819974269407039199370106392985364845583201434867940495624194827311716514382071434732409213927348346592894745656067246288690519732193 : Int) * 1099511627776 < ((1146450297863 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53599020619831446701551827790114068377433149579094856695874566566483214156843838280344284972207190986863517915701627301731267696871960791829757026979807231 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P06AtanPositive.lo) = N3.frac (1146450297863) 1099511627776 := root129_rdn_cert (1146450297863 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1146450297865 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131691425845882371712815688945514457093792218420390175137699104911936371293652972844015952244246677827334153237683183677196218483035003749730105083010482175 rfl
  have hInt17 : (416725532301762811375349625517066147656840389687523462433603914743876463651971839476915744387479355135378909242490943815726514003302157340824562004627050651 : Int) * 1099511627776 ≤ (1146450297865 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267972274543468365406255245213606200254349567372581529273674503756177602498681126963458118549228417517936205475137372780519432522347652250269894916989517824 rfl
  have hBridge18 : (rup q11EdgeS004G011082P06AtanPositive.hi) = N3.frac (1146450297865) 1099511627776 := root129_rup_cert (1146450297865 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P06AtanValue.lo = N3.frac (1146450297863) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082P06AtanValue.hi = N3.frac (1146450297865) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1146450297863 : Int) * 1099511627776 = (1146450297863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P06AtanPositive.lo) = q11EdgeS004G011082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1146450297865 : Int) * 1099511627776 = (1146450297865 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P06AtanPositive.hi) = q11EdgeS004G011082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P06 : EV := ⟨⟨((-62010108019 : Rat) / 549755813888), ((-62010108017 : Rat) / 549755813888)⟩, ⟨((647479974861 : Rat) / 2199023255552), ((647479974863 : Rat) / 2199023255552)⟩, ⟨((1146450297863 : Rat) / 1099511627776), ((1146450297865 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082P06AtU_exact : edge q11EdgeS004G011082P06U q11EdgeS004G011082Y = q11EdgeS004G011082P06 := by
  refine q11Edge082_exact q11EdgeS004G011082P06U q11EdgeS004G011082Y q11EdgeS004G011082P06LogArgument q11EdgeS004G011082P06AtanArgument q11EdgeS004G011082P06LogValue q11EdgeS004G011082P06AtanValue q11EdgeS004G011082P06
    q11EdgeS004G011082P06LogArgument_exact q11EdgeS004G011082P06AtanArgument_exact q11EdgeS004G011082P06LogValue_exact q11EdgeS004G011082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P06U = N3.frac (6417216691583269715409) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (6417216691583269715409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6417216691583269715409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P06LogValue.lo = N3.frac (647479974861) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082P06LogValue.hi = N3.frac (647479974863) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (647479974861 : Int) * (2199023255552 : Int) = (647479974861 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) = N3.frac (647479974861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (647479974863 : Int) * (2199023255552 : Int) = (647479974863 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) = N3.frac (647479974863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P06AtanValue.lo = N3.frac (1146450297863) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082P06AtanValue.hi = N3.frac (1146450297865) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((647479974861 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1551543280691 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1551543280691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6417216691583269715409 : Int) * (-1551543280691 : Int) * (12170496900550460366131466076160000 : Int) = (-9956589438564151421254385774867619 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) - (1 : Rat))) = N3.frac (-9956589438564151421254385774867619) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1146450297863 : Int) * (9508200703555047161040207872 : Int) = (6706101065253921056264296875 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.lo) = N3.frac (6706101065253921056264296875) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9956589438564151421254385774867619 : Int) * 9508200703555047161040207872 + (6706101065253921056264296875 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (-1372780075039132469236085774867619 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.lo)) = N3.frac (-1372780075039132469236085774867619) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((647479974863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1551543280689 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1551543280689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6417216691583269715409 : Int) * (-1551543280689 : Int) * (12170496900550460366131466076160000 : Int) = (-9956589438551316987871219235436801 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9956589438551316987871219235436801) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1146450297865 : Int) * (9508200703555047161040207872 : Int) = (6706101065265619951676953125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.hi) = N3.frac (6706101065265619951676953125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9956589438551316987871219235436801 : Int) * 9508200703555047161040207872 + (6706101065265619951676953125 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (-1372780075011323449724719235436801 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.hi)) = N3.frac (-1372780075011323449724719235436801) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-124020216038 : Int) * 12170496900550460366131466076160000 ≤ (-1372780075039132469236085774867619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11341527579318087511577323850694656 rfl
  have hInt80 : (-1372780075039132469236085774867619 : Int) * 1099511627776 < ((-124020216038 : Int)+1) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828969321232372854554142225465343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.lo))) = N3.frac (-124020216038) 1099511627776 := root129_rdn_cert (-124020216038 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-124020216034 : Int)-1) * 12170496900550460366131466076160000 < (-1372780075011323449724719235436801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5406377187463874316941713341415423 rfl
  have hInt84 : (-1372780075011323449724719235436801 : Int) * 1099511627776 ≤ (-124020216034 : Int) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6764119713086586049189752734744576 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.hi))) = N3.frac (-124020216034) 1099511627776 := root129_rup_cert (-124020216034 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P06.g.lo = N3.frac (-62010108019) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-124020216038 : Int) * 549755813888 = (-62010108019 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.lo))) = q11EdgeS004G011082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P06.g.hi = N3.frac (-62010108017) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-124020216034 : Int) * 549755813888 = (-62010108017 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P06AtanValue.hi))) = q11EdgeS004G011082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P06.l.lo = N3.frac (647479974861) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (647479974861 : Int) * 2199023255552 = (647479974861 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.lo) = q11EdgeS004G011082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P06.l.hi = N3.frac (647479974863) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (647479974863 : Int) * 2199023255552 = (647479974863 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P06LogValue.hi) = q11EdgeS004G011082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P06.a.lo = N3.frac (1146450297863) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1146450297863 : Int) * 1099511627776 = (1146450297863 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082P06AtanValue.lo = q11EdgeS004G011082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P06.a.hi = N3.frac (1146450297865) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1146450297865 : Int) * 1099511627776 = (1146450297865 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082P06AtanValue.hi = q11EdgeS004G011082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P06_exact : edge (q11EdgeS004G011082X - pinnedEdge 6) q11EdgeS004G011082Y = q11EdgeS004G011082P06 := by
  rw [q11EdgeS004G011082P06U_exact]
  exact q11EdgeS004G011082P06AtU_exact

end Li2Lean.P0.Q11Data
end
