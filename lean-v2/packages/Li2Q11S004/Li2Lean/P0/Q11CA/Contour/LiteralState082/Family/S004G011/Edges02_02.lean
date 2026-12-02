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
def q11EdgeS004G011082P02U : Rat := ((9184467303831891817909 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082P02LogArgument : Rat := ((98369329012087051889331424655557940813132281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082P02AtanArgument : Rat := ((9184467303831891817909 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082P02U_exact : q11EdgeS004G011082X - pinnedEdge 2 = q11EdgeS004G011082P02U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (16 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (9184467303831891817909 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 2) = N3.frac (9184467303831891817909) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P02U = N3.frac (9184467303831891817909) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9184467303831891817909 : Int) * 5534501224497244205000 = (9184467303831891817909 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 2) = q11EdgeS004G011082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P02LogArgument_exact : q11EdgeS004G011082P02U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P02LogArgument := by
  have hBridge1 : q11EdgeS004G011082P02U = N3.frac (9184467303831891817909) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9184467303831891817909 : Int) * (9184467303831891817909 : Int) * (30630703803961495498646065639406082025000000 : Int) = (84354439655157060212128924655557940813132281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082P02U * q11EdgeS004G011082P02U) = N3.frac (84354439655157060212128924655557940813132281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02U ^ 2) = (q11EdgeS004G011082P02U * q11EdgeS004G011082P02U) := pow_two q11EdgeS004G011082P02U
  have hBridge8 : (q11EdgeS004G011082P02U ^ 2) = N3.frac (84354439655157060212128924655557940813132281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((84354439655157060212128924655557940813132281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (98369329012087051889331424655557940813132281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P02U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (98369329012087051889331424655557940813132281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P02LogArgument = N3.frac (98369329012087051889331424655557940813132281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98369329012087051889331424655557940813132281 : Int) * 30630703803961495498646065639406082025000000 = (98369329012087051889331424655557940813132281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P02U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P02AtanArgument_exact : q11EdgeS004G011082P02U / q11EdgeS004G011082Y = q11EdgeS004G011082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P02U = N3.frac (9184467303831891817909) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9184467303831891817909 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (9184467303831891817909 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P02U / q11EdgeS004G011082Y) = N3.frac (9184467303831891817909) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P02AtanArgument = N3.frac (9184467303831891817909) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9184467303831891817909 : Int) * 3743646532050000000000 = (9184467303831891817909 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P02U / q11EdgeS004G011082Y) = q11EdgeS004G011082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P02LogK : Int := 2
def q11EdgeS004G011082P02LogDown : Rat := ((441379921261 : Rat) / 549755813888)
def q11EdgeS004G011082P02LogUp : Rat := ((882759842523 : Rat) / 1099511627776)
def q11EdgeS004G011082P02LogY : Rat := ((-108375892627 : Rat) / 991135735149)
theorem q11EdgeS004G011082P02LogK_exact : logRed q11EdgeS004G011082P02LogArgument = q11EdgeS004G011082P02LogK := by
  have hBridge1 : q11EdgeS004G011082P02LogArgument = N3.frac (98369329012087051889331424655557940813132281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-75632056342517044360493145187342563725879 : Int) * 98369329012087051889331424655557940813132281 + (242889444585845884903183802442240611849754 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P02LogArgument.num = (98369329012087051889331424655557940813132281 : Int) ∧ q11EdgeS004G011082P02LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (-75632056342517044360493145187342563725879) (242889444585845884903183802442240611849754) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 98369329012087051889331424655557940813132281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (98369329012087051889331424655557940813132281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 98369329012087051889331424655557940813132281 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (98369329012087051889331424655557940813132281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (98369329012087051889331424655557940813132281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P02LogArgument / pow2z (2 : Int)) = N3.frac (98369329012087051889331424655557940813132281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (98369329012087051889331424655557940813132281 : Int) * 3 ≤ (4 : Int) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194983273827122772310342776263823489960603157 rfl
  have hBridge42 : (q11EdgeS004G011082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (122522815215845981994584262557624328100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122522815215845981994584262557624328099999999 rfl
  have hInt45 : (2 : Int) * 122522815215845981994584262557624328100000000 ≤ (98369329012087051889331424655557940813132281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50062356604569191678825748851425166239396843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 98369329012087051889331424655557940813132281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G011082P02LogDown_exact : rdn (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK) = q11EdgeS004G011082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogArgument = N3.frac (98369329012087051889331424655557940813132281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98369329012087051889331424655557940813132281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (98369329012087051889331424655557940813132281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK) = N3.frac (98369329012087051889331424655557940813132281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (122522815215845981994584262557624328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (882759842522 : Int) * 122522815215845981994584262557624328100000000 ≤ (98369329012087051889331424655557940813132281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20431897306119859153658804937679851321837056 rfl
  have hInt18 : (98369329012087051889331424655557940813132281 : Int) * 1099511627776 < ((882759842522 : Int)+1) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102090917909726122840925457619944476778162943 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK)) = N3.frac (882759842522) 1099511627776 := root129_rdn_cert (882759842522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P02LogDown = N3.frac (441379921261) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (882759842522 : Int) * 549755813888 = (441379921261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK)) = q11EdgeS004G011082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P02LogUp_exact : rup (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK) = q11EdgeS004G011082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogArgument = N3.frac (98369329012087051889331424655557940813132281) (30630703803961495498646065639406082025000000) := rfl
  have hInt10 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122522815215845981994584262557624328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98369329012087051889331424655557940813132281 : Int) * 1 * (122522815215845981994584262557624328100000000 : Int) = (98369329012087051889331424655557940813132281 : Int) * 30630703803961495498646065639406082025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK) = N3.frac (98369329012087051889331424655557940813132281) (122522815215845981994584262557624328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (122522815215845981994584262557624328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((882759842523 : Int)-1) * 122522815215845981994584262557624328100000000 < (98369329012087051889331424655557940813132281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20431897306119859153658804937679851321837055 rfl
  have hInt18 : (98369329012087051889331424655557940813132281 : Int) * 1099511627776 ≤ (882759842523 : Int) * 122522815215845981994584262557624328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102090917909726122840925457619944476778162944 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK)) = N3.frac (882759842523) 1099511627776 := root129_rup_cert (882759842523 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P02LogUp = N3.frac (882759842523) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (882759842523 : Int) * 1099511627776 = (882759842523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P02LogArgument / pow2z q11EdgeS004G011082P02LogK)) = q11EdgeS004G011082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P02LogY_exact : logCoordinate q11EdgeS004G011082P02LogDown = q11EdgeS004G011082P02LogY := by
  have hBridge1 : q11EdgeS004G011082P02LogDown = N3.frac (441379921261) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((441379921261 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-108375892627 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P02LogDown - (1 : Rat)) = N3.frac (-108375892627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((441379921261 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (991135735149 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P02LogDown + (1 : Rat)) = N3.frac (991135735149) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108375892627 : Int) * 549755813888 * (991135735149 : Int) = (-108375892627 : Int) * 549755813888 * (991135735149 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P02LogDown - (1 : Rat)) / (q11EdgeS004G011082P02LogDown + (1 : Rat))) = N3.frac (-108375892627) (991135735149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P02LogDown = ((q11EdgeS004G011082P02LogDown - (1 : Rat)) / (q11EdgeS004G011082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P02LogDown = N3.frac (-108375892627) (991135735149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt23 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108375892627 : Int) * 991135735149 = (-108375892627 : Int) * 991135735149 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P02LogDown = q11EdgeS004G011082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P02LogH0 : Rat := ((16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932 : Rat) / 16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685)
def q11EdgeS004G011082P02LogH1 : Rat := ((5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343 : Rat) / 17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685)
def q11EdgeS004G011082P02LogH2 : Rat := ((3505887782946684434850748953476633570580176066043251831083805861417350112 : Rat) / 17379618681720495983119591237065410515021414498208942201359873573485737685)
def q11EdgeS004G011082P02LogH3 : Rat := ((510228935858020669651582671997018359082452569035 : Rat) / 3538375910200726500367741012047369939640800796137)
def q11EdgeS004G011082P02LogH4 : Rat := ((404131796566930618934236 : Rat) / 3601950166794278471524737)
def q11EdgeS004G011082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P02LogP1 : Rat := ((11745334102699032961129 : Rat) / 982350045489348674052201)
def q11EdgeS004G011082P02LogP2 : Rat := ((137952873184024897758029615323060778024954641 : Rat) / 965011611872925409191202094194737256265672944401)
def q11EdgeS004G011082P02LogP3 : Rat := ((1620302585973642558692530927998144418490907919562889996954141149689 : Rat) / 947979200821117962715614067476295119001168063538669574619629467644676601)
def q11EdgeS004G011082P02LogP4 : Rat := ((19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881 : Rat) / 931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801)
def q11EdgeS004G011082P02LogP5 : Rat := ((223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649 : Rat) / 914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001)
def q11EdgeS004G011082P02LogP6 : Rat := ((2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721 : Rat) / 898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201)
theorem q11EdgeS004G011082P02LogH6_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 6 0 = q11EdgeS004G011082P02LogH6 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P02LogH5_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 5 1 = q11EdgeS004G011082P02LogH5 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11745334102699032961129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 982350045489348674052201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH6)) = q11EdgeS004G011082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 5 0 q11EdgeS004G011082P02LogH6 q11EdgeS004G011082P02LogH5 q11EdgeS004G011082P02LogH6_exact hBridge32
theorem q11EdgeS004G011082P02LogH4_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 4 2 = q11EdgeS004G011082P02LogH4 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH4 = N3.frac (404131796566930618934236) (3601950166794278471524737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10805850500382835414574211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11745334102699032961129 : Int) * (1 : Int) * (10805850500382835414574211 : Int) = (11745334102699032961129 : Int) * 982350045489348674052201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH5) = N3.frac (11745334102699032961129) (10805850500382835414574211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10805850500382835414574211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3601950166794278471524737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10805850500382835414574211 + (11745334102699032961129 : Int) * 9) * (3601950166794278471524737 : Int) = (404131796566930618934236 : Int) * 9 * 10805850500382835414574211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH5)) = N3.frac (404131796566930618934236) (3601950166794278471524737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3601950166794278471524737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3601950166794278471524737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404131796566930618934236 : Int) * 3601950166794278471524737 = (404131796566930618934236 : Int) * 3601950166794278471524737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH5)) = q11EdgeS004G011082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 4 1 q11EdgeS004G011082P02LogH5 q11EdgeS004G011082P02LogH4 q11EdgeS004G011082P02LogH5_exact hBridge32
theorem q11EdgeS004G011082P02LogH3_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 3 3 = q11EdgeS004G011082P02LogH3 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH3 = N3.frac (510228935858020669651582671997018359082452569035) (3538375910200726500367741012047369939640800796137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P02LogH4 = N3.frac (404131796566930618934236) (3601950166794278471524737) := rfl
  have hInt19 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3601950166794278471524737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3538375910200726500367741012047369939640800796137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11745334102699032961129 : Int) * (404131796566930618934236 : Int) * (3538375910200726500367741012047369939640800796137 : Int) = (4746662972202598170476813133108367705195312444 : Int) * 982350045489348674052201 * 3601950166794278471524737 := rfl
  have hBridge23 : ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH4) = N3.frac (4746662972202598170476813133108367705195312444) (3538375910200726500367741012047369939640800796137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3538375910200726500367741012047369939640800796137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3538375910200726500367741012047369939640800796137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3538375910200726500367741012047369939640800796137 + (4746662972202598170476813133108367705195312444 : Int) * 7) * (3538375910200726500367741012047369939640800796137 : Int) = (510228935858020669651582671997018359082452569035 : Int) * 7 * 3538375910200726500367741012047369939640800796137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH4)) = N3.frac (510228935858020669651582671997018359082452569035) (3538375910200726500367741012047369939640800796137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3538375910200726500367741012047369939640800796137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3538375910200726500367741012047369939640800796137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (510228935858020669651582671997018359082452569035 : Int) * 3538375910200726500367741012047369939640800796137 = (510228935858020669651582671997018359082452569035 : Int) * 3538375910200726500367741012047369939640800796137 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH4)) = q11EdgeS004G011082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 3 2 q11EdgeS004G011082P02LogH4 q11EdgeS004G011082P02LogH3 q11EdgeS004G011082P02LogH4_exact hBridge32
theorem q11EdgeS004G011082P02LogH2_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 2 4 = q11EdgeS004G011082P02LogH2 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH2 = N3.frac (3505887782946684434850748953476633570580176066043251831083805861417350112) (17379618681720495983119591237065410515021414498208942201359873573485737685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P02LogH3 = N3.frac (510228935858020669651582671997018359082452569035) (3538375910200726500367741012047369939640800796137) := rfl
  have hInt19 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3538375910200726500367741012047369939640800796137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3475923736344099196623918247413082103004282899641788440271974714697147537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11745334102699032961129 : Int) * (510228935858020669651582671997018359082452569035 : Int) * (3475923736344099196623918247413082103004282899641788440271974714697147537 : Int) = (5992809320517047645366141212710293515178633280292678162366229344040515 : Int) * 982350045489348674052201 * 3538375910200726500367741012047369939640800796137 := rfl
  have hBridge23 : ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH3) = N3.frac (5992809320517047645366141212710293515178633280292678162366229344040515) (3475923736344099196623918247413082103004282899641788440271974714697147537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3475923736344099196623918247413082103004282899641788440271974714697147537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17379618681720495983119591237065410515021414498208942201359873573485737685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3475923736344099196623918247413082103004282899641788440271974714697147537 + (5992809320517047645366141212710293515178633280292678162366229344040515 : Int) * 5) * (17379618681720495983119591237065410515021414498208942201359873573485737685 : Int) = (3505887782946684434850748953476633570580176066043251831083805861417350112 : Int) * 5 * 3475923736344099196623918247413082103004282899641788440271974714697147537 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH3)) = N3.frac (3505887782946684434850748953476633570580176066043251831083805861417350112) (17379618681720495983119591237065410515021414498208942201359873573485737685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17379618681720495983119591237065410515021414498208942201359873573485737685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17379618681720495983119591237065410515021414498208942201359873573485737685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3505887782946684434850748953476633570580176066043251831083805861417350112 : Int) * 17379618681720495983119591237065410515021414498208942201359873573485737685 = (3505887782946684434850748953476633570580176066043251831083805861417350112 : Int) * 17379618681720495983119591237065410515021414498208942201359873573485737685 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH3)) = q11EdgeS004G011082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 2 3 q11EdgeS004G011082P02LogH3 q11EdgeS004G011082P02LogH2 q11EdgeS004G011082P02LogH3_exact hBridge32
theorem q11EdgeS004G011082P02LogH1_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 1 5 = q11EdgeS004G011082P02LogH1 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH1 = N3.frac (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343) (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P02LogH2 = N3.frac (3505887782946684434850748953476633570580176066043251831083805861417350112) (17379618681720495983119591237065410515021414498208942201359873573485737685) := rfl
  have hInt19 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17379618681720495983119591237065410515021414498208942201359873573485737685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11745334102699032961129 : Int) * (3505887782946684434850748953476633570580176066043251831083805861417350112 : Int) * (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) = (41177823337279597858784304613136368662805534897815158632554957198123452461612656285687879796448 : Int) * 982350045489348674052201 * 17379618681720495983119591237065410515021414498208942201359873573485737685 := rfl
  have hBridge23 : ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH2) = N3.frac (41177823337279597858784304613136368662805534897815158632554957198123452461612656285687879796448) (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 + (41177823337279597858784304613136368662805534897815158632554957198123452461612656285687879796448 : Int) * 3) * (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) = (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343 : Int) * 3 * 17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH2)) = N3.frac (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343) (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343 : Int) * 17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 = (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343 : Int) * 17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH2)) = q11EdgeS004G011082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 1 4 q11EdgeS004G011082P02LogH2 q11EdgeS004G011082P02LogH1 q11EdgeS004G011082P02LogH2_exact hBridge32
theorem q11EdgeS004G011082P02LogH0_exact : hsum (q11EdgeS004G011082P02LogY ^ 2) 0 6 = q11EdgeS004G011082P02LogH0 := by
  have hBridge1 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt2 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge6 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge8 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P02LogH0 = N3.frac (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932) (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P02LogH1 = N3.frac (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343) (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685) := rfl
  have hInt19 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11745334102699032961129 : Int) * (5732134224195834019149662942906203586485993460643363342467829945700498566982952616111057440761343 : Int) * (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) = (67325831584695593591778754218313894149310649296608514182740968297880012182552843410109032097158656456353796101484836247 : Int) * 982350045489348674052201 * 17072869202575663263872635914879201653469563777236644551505824965507125343564019879476108682894685 := rfl
  have hBridge23 : ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH1) = N3.frac (67325831584695593591778754218313894149310649296608514182740968297880012182552843410109032097158656456353796101484836247) (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 + (67325831584695593591778754218313894149310649296608514182740968297880012182552843410109032097158656456353796101484836247 : Int) * 1) * (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) = (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932 : Int) * 1 * 16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH1)) = N3.frac (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932) (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932 : Int) * 16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 = (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932 : Int) * 16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P02LogY ^ 2) * q11EdgeS004G011082P02LogH1)) = q11EdgeS004G011082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 0 5 q11EdgeS004G011082P02LogH1 q11EdgeS004G011082P02LogH0 q11EdgeS004G011082P02LogH1_exact hBridge32
theorem q11EdgeS004G011082P02LogP0_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P02LogP0 := by
  have hBridge1 : q11EdgeS004G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P02LogP1_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P02LogP1 := by
  have hBridge1 : q11EdgeS004G011082P02LogP1 = N3.frac (11745334102699032961129) (982350045489348674052201) := rfl
  have hBridge2 : q11EdgeS004G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt4 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge8 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge10 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11745334102699032961129 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 1 * 982350045489348674052201 := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogP0 * (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11745334102699032961129 : Int) * 982350045489348674052201 = (11745334102699032961129 : Int) * 982350045489348674052201 := rfl
  have hBridge19 : (q11EdgeS004G011082P02LogP0 * (q11EdgeS004G011082P02LogY ^ 2)) = q11EdgeS004G011082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 0 q11EdgeS004G011082P02LogP0 q11EdgeS004G011082P02LogP1 q11EdgeS004G011082P02LogP0_exact hBridge19
theorem q11EdgeS004G011082P02LogP2_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P02LogP2 := by
  have hBridge1 : q11EdgeS004G011082P02LogP2 = N3.frac (137952873184024897758029615323060778024954641) (965011611872925409191202094194737256265672944401) := rfl
  have hBridge2 : q11EdgeS004G011082P02LogP1 = N3.frac (11745334102699032961129) (982350045489348674052201) := rfl
  have hBridge3 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt4 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge8 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge10 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge9.trans hBridge8
  have hInt11 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965011611872925409191202094194737256265672944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11745334102699032961129 : Int) * (11745334102699032961129 : Int) * (965011611872925409191202094194737256265672944401 : Int) = (137952873184024897758029615323060778024954641 : Int) * 982350045489348674052201 * 982350045489348674052201 := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogP1 * (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (137952873184024897758029615323060778024954641) (965011611872925409191202094194737256265672944401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (965011611872925409191202094194737256265672944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (965011611872925409191202094194737256265672944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137952873184024897758029615323060778024954641 : Int) * 965011611872925409191202094194737256265672944401 = (137952873184024897758029615323060778024954641 : Int) * 965011611872925409191202094194737256265672944401 := rfl
  have hBridge19 : (q11EdgeS004G011082P02LogP1 * (q11EdgeS004G011082P02LogY ^ 2)) = q11EdgeS004G011082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 1 q11EdgeS004G011082P02LogP1 q11EdgeS004G011082P02LogP2 q11EdgeS004G011082P02LogP1_exact hBridge19
theorem q11EdgeS004G011082P02LogP3_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P02LogP3 := by
  have hBridge1 : q11EdgeS004G011082P02LogP3 = N3.frac (1620302585973642558692530927998144418490907919562889996954141149689) (947979200821117962715614067476295119001168063538669574619629467644676601) := rfl
  have hBridge2 : q11EdgeS004G011082P02LogP2 = N3.frac (137952873184024897758029615323060778024954641) (965011611872925409191202094194737256265672944401) := rfl
  have hBridge3 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt4 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge8 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge10 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge9.trans hBridge8
  have hInt11 : (965011611872925409191202094194737256265672944401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (947979200821117962715614067476295119001168063538669574619629467644676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137952873184024897758029615323060778024954641 : Int) * (11745334102699032961129 : Int) * (947979200821117962715614067476295119001168063538669574619629467644676601 : Int) = (1620302585973642558692530927998144418490907919562889996954141149689 : Int) * 965011611872925409191202094194737256265672944401 * 982350045489348674052201 := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogP2 * (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (1620302585973642558692530927998144418490907919562889996954141149689) (947979200821117962715614067476295119001168063538669574619629467644676601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (947979200821117962715614067476295119001168063538669574619629467644676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947979200821117962715614067476295119001168063538669574619629467644676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1620302585973642558692530927998144418490907919562889996954141149689 : Int) * 947979200821117962715614067476295119001168063538669574619629467644676601 = (1620302585973642558692530927998144418490907919562889996954141149689 : Int) * 947979200821117962715614067476295119001168063538669574619629467644676601 := rfl
  have hBridge19 : (q11EdgeS004G011082P02LogP2 * (q11EdgeS004G011082P02LogY ^ 2)) = q11EdgeS004G011082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 2 q11EdgeS004G011082P02LogP2 q11EdgeS004G011082P02LogP3 q11EdgeS004G011082P02LogP2_exact hBridge19
theorem q11EdgeS004G011082P02LogP4_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P02LogP4 := by
  have hBridge1 : q11EdgeS004G011082P02LogP4 = N3.frac (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881) (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801) := rfl
  have hBridge2 : q11EdgeS004G011082P02LogP3 = N3.frac (1620302585973642558692530927998144418490907919562889996954141149689) (947979200821117962715614067476295119001168063538669574619629467644676601) := rfl
  have hBridge3 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt4 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge8 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge10 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge9.trans hBridge8
  have hInt11 : (947979200821117962715614067476295119001168063538669574619629467644676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1620302585973642558692530927998144418490907919562889996954141149689 : Int) * (11745334102699032961129 : Int) * (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 : Int) = (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881 : Int) * 947979200821117962715614067476295119001168063538669574619629467644676601 * 982350045489348674052201 := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogP3 * (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881) (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881 : Int) * 931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 = (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881 : Int) * 931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 := rfl
  have hBridge19 : (q11EdgeS004G011082P02LogP3 * (q11EdgeS004G011082P02LogY ^ 2)) = q11EdgeS004G011082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 3 q11EdgeS004G011082P02LogP3 q11EdgeS004G011082P02LogP4 q11EdgeS004G011082P02LogP3_exact hBridge19
theorem q11EdgeS004G011082P02LogP5_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P02LogP5 := by
  have hBridge1 : q11EdgeS004G011082P02LogP5 = N3.frac (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649) (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001) := rfl
  have hBridge2 : q11EdgeS004G011082P02LogP4 = N3.frac (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881) (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801) := rfl
  have hBridge3 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt4 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge8 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge10 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge9.trans hBridge8
  have hInt11 : (931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19030995219727655732368051500655368304476177349658967959475874117475445472964130107438881 : Int) * (11745334102699032961129 : Int) * (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 : Int) = (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649 : Int) * 931247411049581632574871049902501908371067115121998793718499543573115927830764720698696837248801 * 982350045489348674052201 := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogP4 * (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649) (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649 : Int) * 914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 = (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649 : Int) * 914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 := rfl
  have hBridge19 : (q11EdgeS004G011082P02LogP4 * (q11EdgeS004G011082P02LogY ^ 2)) = q11EdgeS004G011082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 4 q11EdgeS004G011082P02LogP4 q11EdgeS004G011082P02LogP5 q11EdgeS004G011082P02LogP4_exact hBridge19
theorem q11EdgeS004G011082P02LogP6_exact : (q11EdgeS004G011082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P02LogP6 := by
  have hBridge1 : q11EdgeS004G011082P02LogP6 = N3.frac (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721) (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201) := rfl
  have hBridge2 : q11EdgeS004G011082P02LogP5 = N3.frac (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649) (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001) := rfl
  have hBridge3 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hInt4 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge8 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge10 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge9.trans hBridge8
  have hInt11 : (914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223525397162569510967576327689470502867713059261557528762528005909266059020421626628581306671824483895816256649 : Int) * (11745334102699032961129 : Int) * (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 : Int) = (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721 : Int) * 914810936606394699802755808000387560093721639057927390368147276373760632442777371769101906541298738566932251041098661001 * 982350045489348674052201 := rfl
  have hBridge15 : (q11EdgeS004G011082P02LogP5 * (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721) (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721 : Int) * 898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 = (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721 : Int) * 898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 := rfl
  have hBridge19 : (q11EdgeS004G011082P02LogP5 * (q11EdgeS004G011082P02LogY ^ 2)) = q11EdgeS004G011082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02LogY ^ 2) 5 q11EdgeS004G011082P02LogP5 q11EdgeS004G011082P02LogP6 q11EdgeS004G011082P02LogP5_exact hBridge19
def q11EdgeS004G011082P02LogPositive : QI := ⟨((641414489815 : Rat) / 549755813888), ((641414489817 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P02LogPositive_exact : logPos q11EdgeS004G011082P02LogArgument q11EdgeS004G011082P02LogK = q11EdgeS004G011082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P02LogArgument q11EdgeS004G011082P02LogK q11EdgeS004G011082P02LogDown q11EdgeS004G011082P02LogUp q11EdgeS004G011082P02LogY q11EdgeS004G011082P02LogH0 q11EdgeS004G011082P02LogP6 q11EdgeS004G011082P02LogPositive
    q11EdgeS004G011082P02LogDown_exact q11EdgeS004G011082P02LogUp_exact q11EdgeS004G011082P02LogY_exact q11EdgeS004G011082P02LogH0_exact q11EdgeS004G011082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P02LogDown = N3.frac (441379921261) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082P02LogUp = N3.frac (882759842523) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P02LogY = N3.frac (-108375892627) (991135735149) := rfl
  have hBridge7 : q11EdgeS004G011082P02LogH0 = N3.frac (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932) (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685) := rfl
  have hBridge8 : q11EdgeS004G011082P02LogP6 = N3.frac (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721) (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (441379921261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441379921260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (991135735149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991135735148 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108375892627 : Int) * 1 < (0 : Int) * 991135735149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108375892626 rfl
  have hBridge16 : q11EdgeS004G011082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082P02LogY) = N3.frac (108375892627) (991135735149) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108375892627) (991135735149))
  have hInt18 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108375892627 : Int) * (16838859669368598423308968567558752495867540698691944004265441035150158273633471325843643985354302196850111731854960287932 : Int) * (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) = (-1824926447488611943610014271523865356006208851975990682756167867632233285885356773562914090747172215438337926664466191702267435877364 : Int) * 991135735149 * 16771533837783902829717189813340438601718230049395335490082700066852278261450918482433534953257143540393757935753475451685 := rfl
  have hBridge22 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0) = N3.frac (-1824926447488611943610014271523865356006208851975990682756167867632233285885356773562914090747172215438337926664466191702267435877364) (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1824926447488611943610014271523865356006208851975990682756167867632233285885356773562914090747172215438337926664466191702267435877364 : Int) * (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) = (-3649852894977223887220028543047730712012417703951981365512335735264466571770713547125828181494344430876675853328932383404534871754728 : Int) * 1 * 16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) = N3.frac (-3649852894977223887220028543047730712012417703951981365512335735264466571770713547125828181494344430876675853328932383404534871754728) (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (890698564471397499578606626763379514126659890628026489222179790308598825248030250245897423421762420739848513074812102695018956388773038072662041831997801949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108375892627 : Int) * (2625380470112873335379023997753023085908333190109236726193276064983613699830248708995128719876548261127222007156138556017846704796721 : Int) * (890698564471397499578606626763379514126659890628026489222179790308598825248030250245897423421762420739848513074812102695018956388773038072662041831997801949 : Int) = (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * 991135735149 * 898664565189445499475790011084089105590699556297414960357437784457787303334209760935620154026991083910244484901137859230501274745611253876913201 := rfl
  have hBridge32 : ((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) = N3.frac (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067) (890698564471397499578606626763379514126659890628026489222179790308598825248030250245897423421762420739848513074812102695018956388773038072662041831997801949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (991135735149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108375892627 : Int) * (-108375892627 : Int) * (982350045489348674052201 : Int) = (11745334102699032961129 : Int) * 991135735149 * 991135735149 := rfl
  have hBridge37 : (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) = N3.frac (11745334102699032961129) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082P02LogY ^ 2) = (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogY) := pow_two q11EdgeS004G011082P02LogY
  have hBridge39 : (q11EdgeS004G011082P02LogY ^ 2) = N3.frac (11745334102699032961129) (982350045489348674052201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 982350045489348674052201 - (11745334102699032961129 : Int) * 1) * (982350045489348674052201 : Int) = (970604711386649641091072 : Int) * 1 * 982350045489348674052201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2)) = N3.frac (970604711386649641091072) (982350045489348674052201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (890698564471397499578606626763379514126659890628026489222179790308598825248030250245897423421762420739848513074812102695018956388773038072662041831997801949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (982350045489348674052201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (880049048779361620527775958344023951212048751098042745009905189342210318297414711209713177790529782202152428930771123716998392977588614822934855790234697728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (970604711386649641091072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * 982350045489348674052201 * (880049048779361620527775958344023951212048751098042745009905189342210318297414711209713177790529782202152428930771123716998392977588614822934855790234697728 : Int) = (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * 890698564471397499578606626763379514126659890628026489222179790308598825248030250245897423421762420739848513074812102695018956388773038072662041831997801949 * (970604711386649641091072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))) = N3.frac (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067) (880049048779361620527775958344023951212048751098042745009905189342210318297414711209713177790529782202152428930771123716998392977588614822934855790234697728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (880049048779361620527775958344023951212048751098042745009905189342210318297414711209713177790529782202152428930771123716998392977588614822934855790234697728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * (440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 : Int) = (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * 1 * 880049048779361620527775958344023951212048751098042745009905189342210318297414711209713177790529782202152428930771123716998392977588614822934855790234697728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2)))) = N3.frac (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067) (440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G011082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((882759842523 : Int) * 549755813888 - (441379921261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G011082P02LogUp - q11EdgeS004G011082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (882759842522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441379921261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (882759842522 : Int) = (1 : Int) * 1099511627776 * (441379921261 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082P02LogUp - q11EdgeS004G011082P02LogDown) / q11EdgeS004G011082P02LogDown) = N3.frac (1) (882759842522) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3649852894977223887220028543047730712012417703951981365512335735264466571770713547125828181494344430876675853328932383404534871754728 : Int) * 440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 - (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * 16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065) * (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) = (-5313846623615293119129837834061413843044115804195740537296608207895670599930877816784851662825673174404371139229695566219940104717296067776072367692314066309 : Int) * 16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 * 440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) = N3.frac (-5313846623615293119129837834061413843044115804195740537296608207895670599930877816784851662825673174404371139229695566219940104717296067776072367692314066309) (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5313846623615293119129837834061413843044115804195740537296608207895670599930877816784851662825673174404371139229695566219940104717296067776072367692314066309 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520) * (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 : Int) = (2692827873874464286071552504938608238979786819794401883233739542967926846405397000226460853227161973764452563770120610597606757901344122379897953430430964049406689629506443 : Int) * 24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogK : Rat) * L2.lo)) = N3.frac (2692827873874464286071552504938608238979786819794401883233739542967926846405397000226460853227161973764452563770120610597606757901344122379897953430430964049406689629506443) (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3649852894977223887220028543047730712012417703951981365512335735264466571770713547125828181494344430876675853328932383404534871754728 : Int) * 440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 + (284527951933975543165488465128537919223053714575819017838847485268033192847249242212761439211384755043307370234345097770924979174795200957676067 : Int) * 16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065) * (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) = (-5313846623583995044417100524313210111879976633081204628693268115933397376551394165571654246182269416091118816174931755494162143962494320066844895586969698939 : Int) * 16622866519888277844130128289407549700924095554562548423894607129566504261048667717468033108427306314943983848583773603037537305776065 * 440024524389680810263887979172011975606024375549021372504952594671105159148707355604856588895264891101076214465385561858499196488794307411467427895117348864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) = N3.frac (-5313846623583995044417100524313210111879976633081204628693268115933397376551394165571654246182269416091118816174931755494162143962494320066844895586969698939) (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (882759842522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5313846623583995044417100524313210111879976633081204628693268115933397376551394165571654246182269416091118816174931755494162143962494320066844895586969698939 : Int) * 882759842522 + (1 : Int) * 24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520) * (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) = (-5313846623556579491878722225338118801836601330995714617281341666371652602443647642515686755170085286762680863170365219800740246922629625415188645574334726779 : Int) * 24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 * 882759842522 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogUp - q11EdgeS004G011082P02LogDown) / q11EdgeS004G011082P02LogDown)) = N3.frac (-5313846623556579491878722225338118801836601330995714617281341666371652602443647642515686755170085286762680863170365219800740246922629625415188645574334726779) (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5313846623556579491878722225338118801836601330995714617281341666371652602443647642515686755170085286762680863170365219800740246922629625415188645574334726779 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520) * (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 : Int) = (2692827873880063653909412450846788469152568015521649811598677251139238258116400776746521056318015254476410924522017419645336082374330234418063869275514840978237925235553397 : Int) * 24201348841432444564513838854460658658331340655196175487772392706910783753178904558267112389239569010559191795596205902217455806883686907630708534231454187520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogUp - q11EdgeS004G011082P02LogDown) / q11EdgeS004G011082P02LogDown)) + ((q11EdgeS004G011082P02LogK : Rat) * L2.hi)) = N3.frac (2692827873880063653909412450846788469152568015521649811598677251139238258116400776746521056318015254476410924522017419645336082374330234418063869275514840978237925235553397) (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1282828979630 : Int) * 2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 ≤ (2692827873874464286071552504938608238979786819794401883233739542967926846405397000226460853227161973764452563770120610597606757901344122379897953430430964049406689629506443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2057620252557621729952539190382831797393036717813009455636357486713585487571392478188657630674939835966019388995871643725321278150182585661404137726325801562247502409760768 rfl
  have hInt115 : (2692827873874464286071552504938608238979786819794401883233739542967926846405397000226460853227161973764452563770120610597606757901344122379897953430430964049406689629506443 : Int) * 1099511627776 < ((1282828979630 : Int)+1) * 2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250400228688605969757719184256742125558789440252421708892717440321820983030538574807702422314978778474821503375897870570014091616404376812532757094026198437752497590239231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogK : Rat) * L2.lo))) = N3.frac (1282828979630) 1099511627776 := root129_rdn_cert (1282828979630 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1282828979634 : Int)-1) * 2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 < (2692827873880063653909412450846788469152568015521649811598677251139238258116400776746521056318015254476410924522017419645336082374330234418063869275514840978237925235553397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290128854740909396636319577721112271687584076873217638330599260577637688220321937140814564100385411694188507529677128781148555375736866629597622537353367960303763636355071 rfl
  have hInt119 : (2692827873880063653909412450846788469152568015521649811598677251139238258116400776746521056318015254476410924522017419645336082374330234418063869275514840978237925235553397 : Int) * 1099511627776 ≤ (1282828979634 : Int) * 2308020481246227699710258374639573922951826158065431164529074927035406470601931052996360052989918614440840892371769514295335369766586962473936894820352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017891626505318303073938796918461651264242081192213526198475666457768782381609115855545488889533202746652384842092385514186814390850095844339272282998632039696236363644928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogUp - q11EdgeS004G011082P02LogDown) / q11EdgeS004G011082P02LogDown)) + ((q11EdgeS004G011082P02LogK : Rat) * L2.hi))) = N3.frac (1282828979634) 1099511627776 := root129_rup_cert (1282828979634 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082P02LogPositive.lo = N3.frac (641414489815) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G011082P02LogPositive.hi = N3.frac (641414489817) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1282828979630 : Int) * 549755813888 = (641414489815 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogK : Rat) * L2.lo))) = q11EdgeS004G011082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1282828979634 : Int) * 549755813888 = (641414489817 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082P02LogY * q11EdgeS004G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P02LogY) * q11EdgeS004G011082P02LogP6) / ((1 : Rat) - (q11EdgeS004G011082P02LogY ^ 2))))) + ((q11EdgeS004G011082P02LogUp - q11EdgeS004G011082P02LogDown) / q11EdgeS004G011082P02LogDown)) + ((q11EdgeS004G011082P02LogK : Rat) * L2.hi))) = q11EdgeS004G011082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082P02LogValue : QI := ⟨((641414489815 : Rat) / 549755813888), ((641414489817 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P02LogValue_exact : logI q11EdgeS004G011082P02LogArgument = q11EdgeS004G011082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P02LogArgument q11EdgeS004G011082P02LogK q11EdgeS004G011082P02LogPositive q11EdgeS004G011082P02LogValue q11EdgeS004G011082P02LogK_exact q11EdgeS004G011082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P02LogArgument = N3.frac (98369329012087051889331424655557940813132281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (98369329012087051889331424655557940813132281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98369329012087051889331424655557940813132280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P02LogPositive.lo = N3.frac (641414489815) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G011082P02LogPositive.hi = N3.frac (641414489817) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G011082P02LogValue.lo = N3.frac (641414489815) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G011082P02LogValue.hi = N3.frac (641414489817) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (641414489815 : Int) * 549755813888 = (641414489815 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G011082P02LogPositive.lo = q11EdgeS004G011082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (641414489817 : Int) * 549755813888 = (641414489817 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G011082P02LogPositive.hi = q11EdgeS004G011082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P02AtanMagnitude : Rat := ((9184467303831891817909 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082P02AtanReduced : Rat := ((3743646532050000000000 : Rat) / 9184467303831891817909)
def q11EdgeS004G011082P02AtanRatio : Rat := ((-1697174239731891817909 : Rat) / 22112581139713783635818)
def q11EdgeS004G011082P02AtanDown : Rat := ((-42194594995 : Rat) / 549755813888)
def q11EdgeS004G011082P02AtanUp : Rat := ((-84389189989 : Rat) / 1099511627776)
def q11EdgeS004G011082P02AtanIndex : Nat := 2
theorem q11EdgeS004G011082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P02AtanArgument = q11EdgeS004G011082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P02AtanArgument = N3.frac (9184467303831891817909) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (9184467303831891817909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9184467303831891817909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P02AtanMagnitude = N3.frac (9184467303831891817909) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9184467303831891817909 : Int) * 3743646532050000000000 = (9184467303831891817909 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P02AtanArgument = q11EdgeS004G011082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P02AtanMagnitude = q11EdgeS004G011082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P02AtanMagnitude = N3.frac (9184467303831891817909) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (1 : Int) * 3743646532050000000000 < (9184467303831891817909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5440820771781891817908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3743646532050000000000 * (9184467303831891817909 : Int) = (3743646532050000000000 : Int) * 1 * (9184467303831891817909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P02AtanMagnitude) = N3.frac (3743646532050000000000) (9184467303831891817909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P02AtanReduced = N3.frac (3743646532050000000000) (9184467303831891817909) := rfl
  have hInt14 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3743646532050000000000 : Int) * 9184467303831891817909 = (3743646532050000000000 : Int) * 9184467303831891817909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P02AtanMagnitude) = q11EdgeS004G011082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P02AtanIndex_exact : atIdx q11EdgeS004G011082P02AtanReduced = q11EdgeS004G011082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P02AtanReduced = N3.frac (3743646532050000000000) (9184467303831891817909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9184467303831891817909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9184467303831891817908 rfl
  have hInt12 : (1 : Int) * 9184467303831891817909 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20764704952568108182091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9184467303831891817909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9184467303831891817908 rfl
  have hInt24 : (3 : Int) * 9184467303831891817909 ≤ (3743646532050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2395770344904324546273 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9184467303831891817909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9184467303831891817908 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3743646532050000000000 : Int) * 8 < (5 : Int) * 9184467303831891817909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15973164262759459089544 rfl
  have hBridge37 : q11EdgeS004G011082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G011082P02AtanIndex]
theorem q11EdgeS004G011082P02AtanRatio_exact : (q11EdgeS004G011082P02AtanReduced - (q11EdgeS004G011082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P02AtanReduced * ((q11EdgeS004G011082P02AtanIndex : Rat) / 4)) = q11EdgeS004G011082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P02AtanReduced = N3.frac (3743646532050000000000) (9184467303831891817909) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G011082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18368934607663783635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3743646532050000000000 : Int) * 2 - (1 : Int) * 9184467303831891817909) * (18368934607663783635818 : Int) = (-1697174239731891817909 : Int) * 9184467303831891817909 * 2 := rfl
  have hBridge16 : (q11EdgeS004G011082P02AtanReduced - ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1697174239731891817909) (18368934607663783635818) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3743646532050000000000 : Int) * (1 : Int) * (9184467303831891817909 : Int) = (1871823266025000000000 : Int) * 9184467303831891817909 * 2 := rfl
  have hBridge22 : (q11EdgeS004G011082P02AtanReduced * ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1871823266025000000000) (9184467303831891817909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9184467303831891817909 + (1871823266025000000000 : Int) * 1) * (9184467303831891817909 : Int) = (11056290569856891817909 : Int) * 1 * 9184467303831891817909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P02AtanReduced * ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11056290569856891817909) (9184467303831891817909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18368934607663783635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9184467303831891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22112581139713783635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11056290569856891817909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1697174239731891817909 : Int) * 9184467303831891817909 * (22112581139713783635818 : Int) = (-1697174239731891817909 : Int) * 18368934607663783635818 * (11056290569856891817909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P02AtanReduced - ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P02AtanReduced * ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1697174239731891817909) (22112581139713783635818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P02AtanRatio = N3.frac (-1697174239731891817909) (22112581139713783635818) := rfl
  have hInt35 : (22112581139713783635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22112581139713783635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1697174239731891817909 : Int) * 22112581139713783635818 = (-1697174239731891817909 : Int) * 22112581139713783635818 := rfl
  have hBridge38 : ((q11EdgeS004G011082P02AtanReduced - ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P02AtanReduced * ((q11EdgeS004G011082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P02AtanDown_exact : rdn q11EdgeS004G011082P02AtanRatio = q11EdgeS004G011082P02AtanDown := by
  have hBridge1 : q11EdgeS004G011082P02AtanRatio = N3.frac (-1697174239731891817909) (22112581139713783635818) := rfl
  have hInt2 : 0 < (22112581139713783635818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84389189990 : Int) * 22112581139713783635818 ≤ (-1697174239731891817909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21489594935737792421436 rfl
  have hInt4 : (-1697174239731891817909 : Int) * 1099511627776 < ((-84389189990 : Int)+1) * 22112581139713783635818 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622986203975991214381 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P02AtanRatio) = N3.frac (-84389189990) 1099511627776 := root129_rdn_cert (-84389189990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84389189990 : Int) * 549755813888 = (-42194594995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P02AtanRatio) = q11EdgeS004G011082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P02AtanUp_exact : rup q11EdgeS004G011082P02AtanRatio = q11EdgeS004G011082P02AtanUp := by
  have hBridge1 : q11EdgeS004G011082P02AtanRatio = N3.frac (-1697174239731891817909) (22112581139713783635818) := rfl
  have hInt2 : 0 < (22112581139713783635818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84389189989 : Int)-1) * 22112581139713783635818 < (-1697174239731891817909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21489594935737792421435 rfl
  have hInt4 : (-1697174239731891817909 : Int) * 1099511627776 ≤ (-84389189989 : Int) * 22112581139713783635818 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622986203975991214382 rfl
  have hBridge5 : (rup q11EdgeS004G011082P02AtanRatio) = N3.frac (-84389189989) 1099511627776 := root129_rup_cert (-84389189989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P02AtanUp = N3.frac (-84389189989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84389189989 : Int) * 1099511627776 = (-84389189989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P02AtanRatio) = q11EdgeS004G011082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P02AtanH0 : Rat := ((249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS004G011082P02AtanH1 : Rat := ((274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713 : Rat) / (99 * 2 ^ 312))
def q11EdgeS004G011082P02AtanH2 : Rat := ((2721643928979276187581893276586906512732848156239564274342322957779524091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G011082P02AtanH3 : Rat := ((9001808300260076260094814216924678697369416401839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G011082P02AtanH4 : Rat := ((3308522549319101518991759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G011082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P02AtanP1 : Rat := ((1780383846792079050025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G011082P02AtanP2 : Rat := ((3169766641918161207466461013788506452500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G011082P02AtanP3 : Rat := ((5643401327371466418328613248742681525349177672064027835718765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G011082P02AtanP4 : Rat := ((10047420564217136414817956498563967228794047644996375243311448266901370389315625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G011082P02AtanP5 : Rat := ((17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G011082P02AtanP6 : Rat := ((31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G011082P02AtanH6_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 6 0 = q11EdgeS004G011082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P02AtanH5_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 5 1 = q11EdgeS004G011082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1780383846792079050025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH6)) = q11EdgeS004G011082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P02AtanDown ^ 2) 5 0 q11EdgeS004G011082P02AtanH6 q11EdgeS004G011082P02AtanH5 q11EdgeS004G011082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_689fbd5163bea82d : q11EdgeS004G011082P02AtanH4 = N3.frac (3308522549319101518991759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanH4_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 4 2 = q11EdgeS004G011082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH4 = N3.frac (3308522549319101518991759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_689fbd5163bea82d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1780383846792079050025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1780383846792079050025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH5) = N3.frac (-1780383846792079050025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1780383846792079050025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308522549319101518991759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH5)) = N3.frac (3308522549319101518991759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308522549319101518991759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308522549319101518991759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH5)) = q11EdgeS004G011082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P02AtanDown ^ 2) 4 1 q11EdgeS004G011082P02AtanH5 q11EdgeS004G011082P02AtanH4 q11EdgeS004G011082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e8bf0ca752fa530b : q11EdgeS004G011082P02AtanH3 = N3.frac (9001808300260076260094814216924678697369416401839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanH3_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 3 3 = q11EdgeS004G011082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH3 = N3.frac (9001808300260076260094814216924678697369416401839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8bf0ca752fa530b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P02AtanH4 = N3.frac (3308522549319101518991759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_689fbd5163bea82d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1780383846792079050025 : Int) * (3308522549319101518991759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5890440103555078041497955072474640964523743975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH4) = N3.frac (-5890440103555078041497955072474640964523743975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5890440103555078041497955072474640964523743975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001808300260076260094814216924678697369416401839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH4)) = N3.frac (9001808300260076260094814216924678697369416401839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001808300260076260094814216924678697369416401839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001808300260076260094814216924678697369416401839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH4)) = q11EdgeS004G011082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P02AtanDown ^ 2) 3 2 q11EdgeS004G011082P02AtanH4 q11EdgeS004G011082P02AtanH3 q11EdgeS004G011082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b686638d9a02cccf : q11EdgeS004G011082P02AtanH2 = N3.frac (2721643928979276187581893276586906512732848156239564274342322957779524091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanH2_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 2 4 = q11EdgeS004G011082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH2 = N3.frac (2721643928979276187581893276586906512732848156239564274342322957779524091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b686638d9a02cccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P02AtanH3 = N3.frac (9001808300260076260094814216924678697369416401839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8bf0ca752fa530b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1780383846792079050025 : Int) * (9001808300260076260094814216924678697369416401839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2289524869957414448454008974959113287558199347981760300407326968999425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH3) = N3.frac (-2289524869957414448454008974959113287558199347981760300407326968999425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2289524869957414448454008974959113287558199347981760300407326968999425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2721643928979276187581893276586906512732848156239564274342322957779524091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH3)) = N3.frac (2721643928979276187581893276586906512732848156239564274342322957779524091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2721643928979276187581893276586906512732848156239564274342322957779524091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2721643928979276187581893276586906512732848156239564274342322957779524091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH3)) = q11EdgeS004G011082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P02AtanDown ^ 2) 2 3 q11EdgeS004G011082P02AtanH3 q11EdgeS004G011082P02AtanH2 q11EdgeS004G011082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25db1f0ed143d0ee : q11EdgeS004G011082P02AtanH1 = N3.frac (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanH1_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 1 5 = q11EdgeS004G011082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH1 = N3.frac (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25db1f0ed143d0ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P02AtanH2 = N3.frac (2721643928979276187581893276586906512732848156239564274342322957779524091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b686638d9a02cccf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1780383846792079050025 : Int) * (2721643928979276187581893276586906512732848156239564274342322957779524091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-969114177574886346183096448460661619758329531179744854864918182977320074246797522279176330455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH2) = N3.frac (-969114177574886346183096448460661619758329531179744854864918182977320074246797522279176330455) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-969114177574886346183096448460661619758329531179744854864918182977320074246797522279176330455 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH2)) = N3.frac (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH2)) = q11EdgeS004G011082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P02AtanDown ^ 2) 1 4 q11EdgeS004G011082P02AtanH2 q11EdgeS004G011082P02AtanH1 q11EdgeS004G011082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9209616767301e33 : q11EdgeS004G011082P02AtanH0 = N3.frac (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanH0_exact : hsum (-q11EdgeS004G011082P02AtanDown ^ 2) 0 6 = q11EdgeS004G011082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge8 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (-1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P02AtanH0 = N3.frac (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9209616767301e33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P02AtanH1 = N3.frac (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25db1f0ed143d0ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1780383846792079050025 : Int) * (274372964671604928962550170362458165653246550303857526271120914075355691452163898379118280188713 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-488489194297779187628529580502632830721929969390641942380412136234293233978310273767974763130019101399185570767367825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH1) = N3.frac (-488489194297779187628529580502632830721929969390641942380412136234293233978310273767974763130019101399185570767367825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-488489194297779187628529580502632830721929969390641942380412136234293233978310273767974763130019101399185570767367825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH1)) = N3.frac (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P02AtanDown ^ 2)) * q11EdgeS004G011082P02AtanH1)) = q11EdgeS004G011082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P02AtanDown ^ 2) 0 5 q11EdgeS004G011082P02AtanH1 q11EdgeS004G011082P02AtanH0 q11EdgeS004G011082P02AtanH1_exact hBridge33
theorem q11EdgeS004G011082P02AtanP0_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e018b0835072b82 : q11EdgeS004G011082P02AtanP1 = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanP1_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP1 = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e018b0835072b82
  have hBridge2 : q11EdgeS004G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge10 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1780383846792079050025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02AtanP0 * (q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1780383846792079050025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1780383846792079050025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P02AtanP0 * (q11EdgeS004G011082P02AtanDown ^ 2)) = q11EdgeS004G011082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02AtanDown ^ 2) 0 q11EdgeS004G011082P02AtanP0 q11EdgeS004G011082P02AtanP1 q11EdgeS004G011082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca0204ca73e197b7 : q11EdgeS004G011082P02AtanP2 = N3.frac (3169766641918161207466461013788506452500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanP2_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP2 = N3.frac (3169766641918161207466461013788506452500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca0204ca73e197b7
  have hBridge2 : q11EdgeS004G011082P02AtanP1 = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e018b0835072b82
  have hBridge3 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge10 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1780383846792079050025 : Int) * (1780383846792079050025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3169766641918161207466461013788506452500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02AtanP1 * (q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (3169766641918161207466461013788506452500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3169766641918161207466461013788506452500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3169766641918161207466461013788506452500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P02AtanP1 * (q11EdgeS004G011082P02AtanDown ^ 2)) = q11EdgeS004G011082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02AtanDown ^ 2) 1 q11EdgeS004G011082P02AtanP1 q11EdgeS004G011082P02AtanP2 q11EdgeS004G011082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0e56557485b1a90 : q11EdgeS004G011082P02AtanP3 = N3.frac (5643401327371466418328613248742681525349177672064027835718765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanP3_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP3 = N3.frac (5643401327371466418328613248742681525349177672064027835718765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0e56557485b1a90
  have hBridge2 : q11EdgeS004G011082P02AtanP2 = N3.frac (3169766641918161207466461013788506452500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca0204ca73e197b7
  have hBridge3 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge10 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3169766641918161207466461013788506452500625 : Int) * (1780383846792079050025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5643401327371466418328613248742681525349177672064027835718765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02AtanP2 * (q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (5643401327371466418328613248742681525349177672064027835718765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5643401327371466418328613248742681525349177672064027835718765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5643401327371466418328613248742681525349177672064027835718765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P02AtanP2 * (q11EdgeS004G011082P02AtanDown ^ 2)) = q11EdgeS004G011082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02AtanDown ^ 2) 2 q11EdgeS004G011082P02AtanP2 q11EdgeS004G011082P02AtanP3 q11EdgeS004G011082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f80afd4a2f54f50f : q11EdgeS004G011082P02AtanP4 = N3.frac (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanP4_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP4 = N3.frac (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f80afd4a2f54f50f
  have hBridge2 : q11EdgeS004G011082P02AtanP3 = N3.frac (5643401327371466418328613248742681525349177672064027835718765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0e56557485b1a90
  have hBridge3 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge10 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5643401327371466418328613248742681525349177672064027835718765625 : Int) * (1780383846792079050025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02AtanP3 * (q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P02AtanP3 * (q11EdgeS004G011082P02AtanDown ^ 2)) = q11EdgeS004G011082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02AtanDown ^ 2) 3 q11EdgeS004G011082P02AtanP3 q11EdgeS004G011082P02AtanP4 q11EdgeS004G011082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a082dd12fb28beb8 : q11EdgeS004G011082P02AtanP5 = N3.frac (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanP5_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP5 = N3.frac (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a082dd12fb28beb8
  have hBridge2 : q11EdgeS004G011082P02AtanP4 = N3.frac (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f80afd4a2f54f50f
  have hBridge3 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge10 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10047420564217136414817956498563967228794047644996375243311448266901370389315625390625 : Int) * (1780383846792079050025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02AtanP4 * (q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P02AtanP4 * (q11EdgeS004G011082P02AtanDown ^ 2)) = q11EdgeS004G011082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02AtanDown ^ 2) 4 q11EdgeS004G011082P02AtanP4 q11EdgeS004G011082P02AtanP5 q11EdgeS004G011082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2efe40cc10e43e79 : q11EdgeS004G011082P02AtanP6 = N3.frac (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanP6_exact : (q11EdgeS004G011082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P02AtanP6 = N3.frac (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2efe40cc10e43e79
  have hBridge2 : q11EdgeS004G011082P02AtanP5 = N3.frac (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a082dd12fb28beb8
  have hBridge3 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42194594995 : Int) * (-42194594995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1780383846792079050025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P02AtanDown ^ 2) = (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanDown) := pow_two q11EdgeS004G011082P02AtanDown
  have hBridge10 : (q11EdgeS004G011082P02AtanDown ^ 2) = N3.frac (1780383846792079050025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17888265274458746645027003700048850768512630927384310296769339388546456494854440549195974813045019541015625 : Int) * (1780383846792079050025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P02AtanP5 * (q11EdgeS004G011082P02AtanDown ^ 2)) = N3.frac (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P02AtanP5 * (q11EdgeS004G011082P02AtanDown ^ 2)) = q11EdgeS004G011082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P02AtanDown ^ 2) 5 q11EdgeS004G011082P02AtanP5 q11EdgeS004G011082P02AtanP6 q11EdgeS004G011082P02AtanP5_exact hBridge19
def q11EdgeS004G011082P02AtanSeries : QI := ⟨((-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265 : Rat) / (1287 * 2 ^ 507)), ((-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS004G011082P02AtanShifted : QI := ⟨((99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227 : Rat) / (613689422607421875 * 2 ^ 507)), ((19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS004G011082P02AtanPositive : QI := ⟨((60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479 : Rat) / (122737884521484375 * 2 ^ 507)), ((304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G011082P02AtanValue : QI := ⟨((325386738903 : Rat) / 274877906944), ((650773477807 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5fd00e1010e43a30 : q11EdgeS004G011082P02AtanSeries.lo = N3.frac (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b4825a58aa0c894 : q11EdgeS004G011082P02AtanSeries.hi = N3.frac (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanSeries_exact : atser q11EdgeS004G011082P02AtanRatio = q11EdgeS004G011082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P02AtanRatio q11EdgeS004G011082P02AtanDown q11EdgeS004G011082P02AtanUp q11EdgeS004G011082P02AtanH0 q11EdgeS004G011082P02AtanP6 q11EdgeS004G011082P02AtanSeries
    q11EdgeS004G011082P02AtanDown_exact q11EdgeS004G011082P02AtanUp_exact q11EdgeS004G011082P02AtanH0_exact q11EdgeS004G011082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P02AtanDown = N3.frac (-42194594995) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082P02AtanUp = N3.frac (-84389189989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P02AtanH0 = N3.frac (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9209616767301e33
  have hBridge7 : q11EdgeS004G011082P02AtanP6 = N3.frac (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2efe40cc10e43e79
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42194594995 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42194594994 rfl
  have hBridge11 : q11EdgeS004G011082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-42194594995 : Int) * (249162622066057641101371468494007304238263298048278428145739974873066599910228016160152816227820806398751609375816618351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-10513315925969552302597434852153040786905266843320082232604707074350521716873774499979963138041562577429628631217026958710929753245 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanH0) = N3.frac (-10513315925969552302597434852153040786905266843320082232604707074350521716873774499979963138041562577429628631217026958710929753245) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082P02AtanDown) = N3.frac (42194594995) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42194594995) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42194594995 : Int) * (31847978541778029085401253559994348300331427312891500973395597093414512733407319701180178416228209869049079239198967773681640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) = N3.frac (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) / (13 : Rat)) = N3.frac (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-10513315925969552302597434852153040786905266843320082232604707074350521716873774499979963138041562577429628631217026958710929753245 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanH0) - (((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) / (13 : Rat))) = N3.frac (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-10513315925969552302597434852153040786905266843320082232604707074350521716873774499979963138041562577429628631217026958710929753245 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1343812555979774624447836161029263461021451199737738025950075489272824546441392261159782051794589850918387884275663173432553646239013671875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-41306911986178260964382890230867906105576299870776992623380282129462406058399140310456245366107947599687230745364109344799205300574938446279627359583493015 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanH0) + (((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) / (13 : Rat))) = N3.frac (-41306911986178260964382890230867906105576299870776992623380282129462406058399140310456245366107947599687230745364109344799205300574938446279627359583493015) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-84389189989 : Int) * 549755813888 - (-42194594995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G011082P02AtanUp - q11EdgeS004G011082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-41306911986178260964382890230867906105576299870776992623380282129462406058399140310456245366107947599687230745364109344799205300574938446279627359583493015 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanH0) + (((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P02AtanUp - q11EdgeS004G011082P02AtanDown)) = N3.frac (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082P02AtanSeries.lo = N3.frac (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fd00e1010e43a30
  have hBridge53 : q11EdgeS004G011082P02AtanSeries.hi = N3.frac (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b4825a58aa0c894
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanH0) - (((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) / (13 : Rat))) = q11EdgeS004G011082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082P02AtanDown * q11EdgeS004G011082P02AtanH0) + (((-q11EdgeS004G011082P02AtanDown) * q11EdgeS004G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P02AtanUp - q11EdgeS004G011082P02AtanDown)) = q11EdgeS004G011082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cfe5d972cab7c9fc : q11EdgeS004G011082P02AtanShifted.lo = N3.frac (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_893e093af31d773a : q11EdgeS004G011082P02AtanShifted.hi = N3.frac (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanShifted_exact : atanS q11EdgeS004G011082P02AtanReduced = q11EdgeS004G011082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P02AtanReduced q11EdgeS004G011082P02AtanRatio q11EdgeS004G011082P02AtanIndex q11EdgeS004G011082P02AtanSeries q11EdgeS004G011082P02AtanShifted
    q11EdgeS004G011082P02AtanIndex_exact q11EdgeS004G011082P02AtanRatio_exact q11EdgeS004G011082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P02AtanSeries.lo = N3.frac (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fd00e1010e43a30
  have hBridge9 : q11EdgeS004G011082P02AtanSeries.hi = N3.frac (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b4825a58aa0c894
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-41306911986178527039268974226243546777136183664942274870717830201591544173346016329716440761775657236533486074154591185600291881883278091901582684290524265 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G011082P02AtanSeries.lo) = N3.frac (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-41306911985687820243648431978696505271256987732654623750136896158862340749922839843188052207771175876708383801164561339384990173174249781155207923159030679 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G011082P02AtanSeries.hi) = N3.frac (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P02AtanShifted.lo = N3.frac (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfe5d972cab7c9fc
  have hBridge21 : q11EdgeS004G011082P02AtanShifted.hi = N3.frac (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_893e093af31d773a
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G011082P02AtanSeries.lo) = q11EdgeS004G011082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G011082P02AtanSeries.hi) = q11EdgeS004G011082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_52b8d35692ac78d6 : q11EdgeS004G011082P02AtanPositive.lo = N3.frac (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a645e005e29f067 : q11EdgeS004G011082P02AtanPositive.hi = N3.frac (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P02AtanPositive_exact : atanP q11EdgeS004G011082P02AtanMagnitude = q11EdgeS004G011082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P02AtanMagnitude q11EdgeS004G011082P02AtanReduced q11EdgeS004G011082P02AtanShifted q11EdgeS004G011082P02AtanPositive
    q11EdgeS004G011082P02AtanReduced_exact q11EdgeS004G011082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P02AtanMagnitude = N3.frac (9184467303831891817909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (1 : Int) * 3743646532050000000000 < (9184467303831891817909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5440820771781891817908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P02AtanShifted.lo = N3.frac (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfe5d972cab7c9fc
  have hBridge24 : q11EdgeS004G011082P02AtanShifted.hi = N3.frac (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_893e093af31d773a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (19904410411606202719972498245003439995614313724319368857710014034729961041937460121801276589056165352198982478290780491699772922565355045997868862214995420282053049204249 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P02AtanShifted.hi) = N3.frac (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (99522052057797026365670698010825085942952660335414325093698912610046330714474986016004505517660414970481705597230388858412790652758327141055328476692997844727853514148227 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P02AtanShifted.lo) = N3.frac (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P02AtanPositive.lo = N3.frac (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52b8d35692ac78d6
  have hBridge46 : q11EdgeS004G011082P02AtanPositive.hi = N3.frac (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a645e005e29f067
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P02AtanShifted.hi) = q11EdgeS004G011082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P02AtanShifted.lo) = q11EdgeS004G011082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P02AtanValue_exact : atanI q11EdgeS004G011082P02AtanArgument = q11EdgeS004G011082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P02AtanArgument q11EdgeS004G011082P02AtanMagnitude q11EdgeS004G011082P02AtanPositive q11EdgeS004G011082P02AtanValue
    q11EdgeS004G011082P02AtanMagnitude_exact q11EdgeS004G011082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P02AtanArgument = N3.frac (9184467303831891817909) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (9184467303831891817909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9184467303831891817909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P02AtanPositive.lo = N3.frac (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52b8d35692ac78d6
  have hBridge10 : q11EdgeS004G011082P02AtanPositive.hi = N3.frac (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a645e005e29f067
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1301546955612 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30493503803835526665222135999395172307122475439835127249453764194922671344440352832153055239371626512891905511097150765631475642863184752209082142761461936280712410824704 rfl
  have hInt13 : (60876047800100329541372955953745857077939790676949906246530298209524423563896460262575836788803374796680331228453963838693046606800340041219987485366669423968382636245479 : Int) * 1099511627776 < ((1301546955612 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20932933114650002957665744125325532147257630923170541501339643895161852532180938087460819380055114823206619421424453377298976129287138744612619700592138063719287589175295 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P02AtanPositive.lo) = N3.frac (1301546955612) 1099511627776 := root129_rdn_cert (1301546955612 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1301546955614 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152607020585371800102528759418651831267148465651430580294321724866890589726675550554891827383400623831371737258515663099224640282564628763727392266469602368251257136611327 rfl
  have hInt17 : (304380239000735634942342233905883537665390058674050068038862151270300734033464451108133174468552818046905209801979001326953770117383188398607214555519084463944867459184253 : Int) * 1099511627776 ≤ (1301546955614 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104525164007055848011910641204951691004752066163597763459645315583532029656430904043177545713733082849120887404092357615427618578186988720381116950298397631748742863388672 rfl
  have hBridge18 : (rup q11EdgeS004G011082P02AtanPositive.hi) = N3.frac (1301546955614) 1099511627776 := root129_rup_cert (1301546955614 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P02AtanValue.lo = N3.frac (325386738903) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G011082P02AtanValue.hi = N3.frac (650773477807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1301546955612 : Int) * 274877906944 = (325386738903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P02AtanPositive.lo) = q11EdgeS004G011082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1301546955614 : Int) * 549755813888 = (650773477807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P02AtanPositive.hi) = q11EdgeS004G011082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P02 : EV := ⟨⟨((15022888561 : Rat) / 137438953472), ((60091554247 : Rat) / 549755813888)⟩, ⟨((641414489815 : Rat) / 1099511627776), ((641414489817 : Rat) / 1099511627776)⟩, ⟨((325386738903 : Rat) / 274877906944), ((650773477807 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G011082P02AtU_exact : edge q11EdgeS004G011082P02U q11EdgeS004G011082Y = q11EdgeS004G011082P02 := by
  refine q11Edge082_exact q11EdgeS004G011082P02U q11EdgeS004G011082Y q11EdgeS004G011082P02LogArgument q11EdgeS004G011082P02AtanArgument q11EdgeS004G011082P02LogValue q11EdgeS004G011082P02AtanValue q11EdgeS004G011082P02
    q11EdgeS004G011082P02LogArgument_exact q11EdgeS004G011082P02AtanArgument_exact q11EdgeS004G011082P02LogValue_exact q11EdgeS004G011082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P02U = N3.frac (9184467303831891817909) (5534501224497244205000) := rfl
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
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (9184467303831891817909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9184467303831891817909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P02LogValue.lo = N3.frac (641414489815) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G011082P02LogValue.hi = N3.frac (641414489817) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (641414489815 : Int) * (1099511627776 : Int) = (641414489815 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) = N3.frac (641414489815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (641414489817 : Int) * (1099511627776 : Int) = (641414489817 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) = N3.frac (641414489817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P02AtanValue.lo = N3.frac (325386738903) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G011082P02AtanValue.hi = N3.frac (650773477807) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((641414489815 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-458097137961 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) - (1 : Rat)) = N3.frac (-458097137961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6085248450275230183065733038080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9184467303831891817909 : Int) * (-458097137961 : Int) * (6085248450275230183065733038080000 : Int) = (-4207378185581771850060286263543549 : Int) * 5534501224497244205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) - (1 : Rat))) = N3.frac (-4207378185581771850060286263543549) (6085248450275230183065733038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2377050175888761790260051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (325386738903 : Int) * (2377050175888761790260051968 : Int) = (1903332713545741830220546875 : Int) * 1106900244899448841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.lo) = N3.frac (1903332713545741830220546875) (2377050175888761790260051968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6085248450275230183065733038080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2377050175888761790260051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6085248450275230183065733038080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4207378185581771850060286263543549 : Int) * 2377050175888761790260051968 + (1903332713545741830220546875 : Int) * 6085248450275230183065733038080000) * (6085248450275230183065733038080000 : Int) = (665153561095327235304313736456451 : Int) * 6085248450275230183065733038080000 * 2377050175888761790260051968 := rfl
  have hBridge57 : ((q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.lo)) = N3.frac (665153561095327235304313736456451) (6085248450275230183065733038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((641414489817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-458097137959 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) - (1 : Rat)) = N3.frac (-458097137959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6085248450275230183065733038080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9184467303831891817909 : Int) * (-458097137959 : Int) * (6085248450275230183065733038080000 : Int) = (-4207378185563402915452622479907731 : Int) * 5534501224497244205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4207378185563402915452622479907731) (6085248450275230183065733038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (650773477807 : Int) * (4754100351777523580520103936 : Int) = (3806665427097333108147421875 : Int) * 1106900244899448841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.hi) = N3.frac (3806665427097333108147421875) (4754100351777523580520103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6085248450275230183065733038080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6085248450275230183065733038080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4207378185563402915452622479907731 : Int) * 4754100351777523580520103936 + (3806665427097333108147421875 : Int) * 6085248450275230183065733038080000) * (6085248450275230183065733038080000 : Int) = (665153561121183462976077520092269 : Int) * 6085248450275230183065733038080000 * 4754100351777523580520103936 := rfl
  have hBridge77 : ((q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.hi)) = N3.frac (665153561121183462976077520092269) (6085248450275230183065733038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6085248450275230183065733038080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (120183108488 : Int) * 6085248450275230183065733038080000 ≤ (665153561095327235304313736456451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5064451446270676935014637922942976 rfl
  have hInt80 : (665153561095327235304313736456451 : Int) * 1099511627776 < ((120183108488 : Int)+1) * 6085248450275230183065733038080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020797004004553248051095115137023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.lo))) = N3.frac (120183108488) 1099511627776 := root129_rdn_cert (120183108488 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6085248450275230183065733038080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((120183108494 : Int)-1) * 6085248450275230183065733038080000 < (665153561121183462976077520092269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3067432170422378398068893489823743 rfl
  have hInt84 : (665153561121183462976077520092269 : Int) * 1099511627776 ≤ (120183108494 : Int) * 6085248450275230183065733038080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3017816279852851784996839548256256 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.hi))) = N3.frac (120183108494) 1099511627776 := root129_rup_cert (120183108494 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P02.g.lo = N3.frac (15022888561) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (120183108488 : Int) * 137438953472 = (15022888561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.lo))) = q11EdgeS004G011082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P02.g.hi = N3.frac (60091554247) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (120183108494 : Int) * 549755813888 = (60091554247 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P02AtanValue.hi))) = q11EdgeS004G011082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P02.l.lo = N3.frac (641414489815) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (641414489815 : Int) * 1099511627776 = (641414489815 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.lo) = q11EdgeS004G011082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P02.l.hi = N3.frac (641414489817) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (641414489817 : Int) * 1099511627776 = (641414489817 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P02LogValue.hi) = q11EdgeS004G011082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P02.a.lo = N3.frac (325386738903) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (325386738903 : Int) * 274877906944 = (325386738903 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G011082P02AtanValue.lo = q11EdgeS004G011082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P02.a.hi = N3.frac (650773477807) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (650773477807 : Int) * 549755813888 = (650773477807 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G011082P02AtanValue.hi = q11EdgeS004G011082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P02_exact : edge (q11EdgeS004G011082X - pinnedEdge 2) q11EdgeS004G011082Y = q11EdgeS004G011082P02 := by
  rw [q11EdgeS004G011082P02U_exact]
  exact q11EdgeS004G011082P02AtU_exact

end Li2Lean.P0.Q11Data
end
