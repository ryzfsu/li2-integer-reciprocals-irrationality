/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082F03U : Rat := ((32070010840442303100789 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082F03LogArgument : Rat := ((1048351830078854585925935817138487564292422521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082F03AtanArgument : Rat := ((10690003613480767700263 : Rat) / 1485718485850000000000)
theorem q11EdgeS004G020082F03U_exact : q11EdgeS004G020082X + frequencyEdge 3 = q11EdgeS004G020082F03U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 2 + (7 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (32070010840442303100789 : Int) * 5757660409708729805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G020082X + frequencyEdge 3) = N3.frac (32070010840442303100789) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082F03U = N3.frac (32070010840442303100789) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32070010840442303100789 : Int) * 5757660409708729805000 = (32070010840442303100789 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X + frequencyEdge 3) = q11EdgeS004G020082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082F03LogArgument_exact : q11EdgeS004G020082F03U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082F03LogArgument := by
  have hBridge1 : q11EdgeS004G020082F03U = N3.frac (32070010840442303100789) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32070010840442303100789 : Int) * (32070010840442303100789 : Int) * (33150653393527298359355878426495338025000000 : Int) = (1028485595306086836073933317138487564292422521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082F03U * q11EdgeS004G020082F03U) = N3.frac (1028485595306086836073933317138487564292422521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03U ^ 2) = (q11EdgeS004G020082F03U * q11EdgeS004G020082F03U) := pow_two q11EdgeS004G020082F03U
  have hBridge8 : (q11EdgeS004G020082F03U ^ 2) = N3.frac (1028485595306086836073933317138487564292422521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1028485595306086836073933317138487564292422521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (1048351830078854585925935817138487564292422521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082F03U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (1048351830078854585925935817138487564292422521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082F03LogArgument = N3.frac (1048351830078854585925935817138487564292422521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1048351830078854585925935817138487564292422521 : Int) * 33150653393527298359355878426495338025000000 = (1048351830078854585925935817138487564292422521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082F03U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082F03AtanArgument_exact : q11EdgeS004G020082F03U / q11EdgeS004G020082Y = q11EdgeS004G020082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G020082F03U = N3.frac (32070010840442303100789) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32070010840442303100789 : Int) * 1151532081941745961 * (1485718485850000000000 : Int) = (10690003613480767700263 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082F03U / q11EdgeS004G020082Y) = N3.frac (10690003613480767700263) (1485718485850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082F03AtanArgument = N3.frac (10690003613480767700263) (1485718485850000000000) := rfl
  have hInt10 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10690003613480767700263 : Int) * 1485718485850000000000 = (10690003613480767700263 : Int) * 1485718485850000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082F03U / q11EdgeS004G020082Y) = q11EdgeS004G020082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082F03LogK : Int := 5
def q11EdgeS004G020082F03LogDown : Rat := ((1086587771635 : Rat) / 1099511627776)
def q11EdgeS004G020082F03LogUp : Rat := ((271646942909 : Rat) / 274877906944)
def q11EdgeS004G020082F03LogY : Rat := ((-12923856141 : Rat) / 2186099399411)
theorem q11EdgeS004G020082F03LogK_exact : logRed q11EdgeS004G020082F03LogArgument = q11EdgeS004G020082F03LogK := by
  have hBridge1 : q11EdgeS004G020082F03LogArgument = N3.frac (1048351830078854585925935817138487564292422521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5293520987433007219770494841088868679679881 : Int) * 1048351830078854585925935817138487564292422521 + (-167401599867704542345884292087836624908453531 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082F03LogArgument.num = (1048351830078854585925935817138487564292422521 : Int) ∧ q11EdgeS004G020082F03LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (5293520987433007219770494841088868679679881) (-167401599867704542345884292087836624908453531) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1048351830078854585925935817138487564292422521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1048351830078854585925935817138487564292422521 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1048351830078854585925935817138487564292422521 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1060820908592873547499388109647850816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048351830078854585925935817138487564292422521 : Int) * 1 * (1060820908592873547499388109647850816800000000 : Int) = (1048351830078854585925935817138487564292422521 : Int) * 33150653393527298359355878426495338025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082F03LogArgument / pow2z (5 : Int)) = N3.frac (1048351830078854585925935817138487564292422521) (1060820908592873547499388109647850816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1060820908592873547499388109647850816800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060820908592873547499388109647850816799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1048351830078854585925935817138487564292422521 : Int) * 3 ≤ (4 : Int) * 1060820908592873547499388109647850816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1098228144134930432219744987175940574322732437 rfl
  have hBridge42 : (q11EdgeS004G020082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1060820908592873547499388109647850816800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060820908592873547499388109647850816799999999 rfl
  have hInt45 : (2 : Int) * 1060820908592873547499388109647850816800000000 ≤ (1048351830078854585925935817138487564292422521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023413673050816662779031232119761059277267563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G020082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1048351830078854585925935817138487564292422521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G020082F03LogDown_exact : rdn (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK) = q11EdgeS004G020082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogArgument = N3.frac (1048351830078854585925935817138487564292422521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1060820908592873547499388109647850816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1048351830078854585925935817138487564292422521 : Int) * 1 * (1060820908592873547499388109647850816800000000 : Int) = (1048351830078854585925935817138487564292422521 : Int) * 33150653393527298359355878426495338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK) = N3.frac (1048351830078854585925935817138487564292422521) (1060820908592873547499388109647850816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1060820908592873547499388109647850816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086587771635 : Int) * 1060820908592873547499388109647850816800000000 ≤ (1048351830078854585925935817138487564292422521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203472790330697889765876640268318259071543296 rfl
  have hInt18 : (1048351830078854585925935817138487564292422521 : Int) * 1099511627776 < ((1086587771635 : Int)+1) * 1060820908592873547499388109647850816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 857348118262175657733511469379532557728456703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK)) = N3.frac (1086587771635) 1099511627776 := root129_rdn_cert (1086587771635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F03LogDown = N3.frac (1086587771635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086587771635 : Int) * 1099511627776 = (1086587771635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK)) = q11EdgeS004G020082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F03LogUp_exact : rup (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK) = q11EdgeS004G020082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogArgument = N3.frac (1048351830078854585925935817138487564292422521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1060820908592873547499388109647850816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1048351830078854585925935817138487564292422521 : Int) * 1 * (1060820908592873547499388109647850816800000000 : Int) = (1048351830078854585925935817138487564292422521 : Int) * 33150653393527298359355878426495338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK) = N3.frac (1048351830078854585925935817138487564292422521) (1060820908592873547499388109647850816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1060820908592873547499388109647850816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086587771636 : Int)-1) * 1060820908592873547499388109647850816800000000 < (1048351830078854585925935817138487564292422521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203472790330697889765876640268318259071543295 rfl
  have hInt18 : (1048351830078854585925935817138487564292422521 : Int) * 1099511627776 ≤ (1086587771636 : Int) * 1060820908592873547499388109647850816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 857348118262175657733511469379532557728456704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK)) = N3.frac (1086587771636) 1099511627776 := root129_rup_cert (1086587771636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F03LogUp = N3.frac (271646942909) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086587771636 : Int) * 274877906944 = (271646942909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082F03LogArgument / pow2z q11EdgeS004G020082F03LogK)) = q11EdgeS004G020082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F03LogY_exact : logCoordinate q11EdgeS004G020082F03LogDown = q11EdgeS004G020082F03LogY := by
  have hBridge1 : q11EdgeS004G020082F03LogDown = N3.frac (1086587771635) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086587771635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12923856141 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082F03LogDown - (1 : Rat)) = N3.frac (-12923856141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086587771635 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186099399411 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082F03LogDown + (1 : Rat)) = N3.frac (2186099399411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12923856141 : Int) * 1099511627776 * (2186099399411 : Int) = (-12923856141 : Int) * 1099511627776 * (2186099399411 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082F03LogDown - (1 : Rat)) / (q11EdgeS004G020082F03LogDown + (1 : Rat))) = N3.frac (-12923856141) (2186099399411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082F03LogDown = ((q11EdgeS004G020082F03LogDown - (1 : Rat)) / (q11EdgeS004G020082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082F03LogDown = N3.frac (-12923856141) (2186099399411) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt23 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12923856141 : Int) * 2186099399411 = (-12923856141 : Int) * 2186099399411 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082F03LogDown = q11EdgeS004G020082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082F03LogH0 : Rat := ((137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036 : Rat) / 137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055)
def q11EdgeS004G020082F03LogH1 : Rat := ((28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303 : Rat) / 86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365)
def q11EdgeS004G020082F03LogH2 : Rat := ((1200668057054961227723231722451363798806702262572859492214426074515869995936 : Rat) / 6003190416792447411024425970187809777258580061940123921075236107719888337855)
def q11EdgeS004G020082F03LogH3 : Rat := ((251237295995338751911038428979397907824061653019431 : Rat) / 1758613265933544553564825996476468016928049543078557)
def q11EdgeS004G020082F03LogH4 : Rat := ((52570839659674463349323060 : Rat) / 473124027826408355807545179)
def q11EdgeS004G020082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F03LogP1 : Rat := ((167026057553263411881 : Rat) / 4779030584105134907146921)
def q11EdgeS004G020082F03LogP2 : Rat := ((27897703901786061643801169360205051958161 : Rat) / 22839133323812266929413324629564519700364279780241)
def q11EdgeS004G020082F03LogP3 : Rat := ((4659643497503619978271090405003484814256325713322034922310841 : Rat) / 109148916668953589291353199457960177768337819308002253110458838322179787961)
def q11EdgeS004G020082F03LogP4 : Rat := ((778281882991729247775014602764963700803041593234118178129261236599465660494501921 : Rat) / 521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081)
def q11EdgeS004G020082F03LogP5 : Rat := ((129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401 : Rat) / 2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601)
def q11EdgeS004G020082F03LogP6 : Rat := ((21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281 : Rat) / 11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521)
theorem q11EdgeS004G020082F03LogH6_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 6 0 = q11EdgeS004G020082F03LogH6 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082F03LogH5_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 5 1 = q11EdgeS004G020082F03LogH5 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167026057553263411881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4779030584105134907146921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH6)) = q11EdgeS004G020082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 5 0 q11EdgeS004G020082F03LogH6 q11EdgeS004G020082F03LogH5 q11EdgeS004G020082F03LogH6_exact hBridge32
theorem q11EdgeS004G020082F03LogH4_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 4 2 = q11EdgeS004G020082F03LogH4 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH4 = N3.frac (52570839659674463349323060) (473124027826408355807545179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52569336425156483978616131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167026057553263411881 : Int) * (1 : Int) * (52569336425156483978616131 : Int) = (167026057553263411881 : Int) * 4779030584105134907146921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH5) = N3.frac (167026057553263411881) (52569336425156483978616131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52569336425156483978616131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473124027826408355807545179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52569336425156483978616131 + (167026057553263411881 : Int) * 9) * (473124027826408355807545179 : Int) = (52570839659674463349323060 : Int) * 9 * 52569336425156483978616131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH5)) = N3.frac (52570839659674463349323060) (473124027826408355807545179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473124027826408355807545179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473124027826408355807545179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52570839659674463349323060 : Int) * 473124027826408355807545179 = (52570839659674463349323060 : Int) * 473124027826408355807545179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH5)) = q11EdgeS004G020082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 4 1 q11EdgeS004G020082F03LogH5 q11EdgeS004G020082F03LogH4 q11EdgeS004G020082F03LogH5_exact hBridge32
theorem q11EdgeS004G020082F03LogH3_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 3 3 = q11EdgeS004G020082F03LogH3 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH3 = N3.frac (251237295995338751911038428979397907824061653019431) (1758613265933544553564825996476468016928049543078557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F03LogH4 = N3.frac (52570839659674463349323060) (473124027826408355807545179) := rfl
  have hInt19 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473124027826408355807545179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251230466561934936223546570925209716704007077582651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167026057553263411881 : Int) * (52570839659674463349323060 : Int) * (251230466561934936223546570925209716704007077582651 : Int) = (975633343402241070265436312598731436367919540 : Int) * 4779030584105134907146921 * 473124027826408355807545179 := rfl
  have hBridge23 : ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH4) = N3.frac (975633343402241070265436312598731436367919540) (251230466561934936223546570925209716704007077582651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251230466561934936223546570925209716704007077582651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1758613265933544553564825996476468016928049543078557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251230466561934936223546570925209716704007077582651 + (975633343402241070265436312598731436367919540 : Int) * 7) * (1758613265933544553564825996476468016928049543078557 : Int) = (251237295995338751911038428979397907824061653019431 : Int) * 7 * 251230466561934936223546570925209716704007077582651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH4)) = N3.frac (251237295995338751911038428979397907824061653019431) (1758613265933544553564825996476468016928049543078557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1758613265933544553564825996476468016928049543078557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1758613265933544553564825996476468016928049543078557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251237295995338751911038428979397907824061653019431 : Int) * 1758613265933544553564825996476468016928049543078557 = (251237295995338751911038428979397907824061653019431 : Int) * 1758613265933544553564825996476468016928049543078557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH4)) = q11EdgeS004G020082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 3 2 q11EdgeS004G020082F03LogH4 q11EdgeS004G020082F03LogH3 q11EdgeS004G020082F03LogH4_exact hBridge32
theorem q11EdgeS004G020082F03LogH2_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 2 4 = q11EdgeS004G020082F03LogH2 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH2 = N3.frac (1200668057054961227723231722451363798806702262572859492214426074515869995936) (6003190416792447411024425970187809777258580061940123921075236107719888337855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F03LogH3 = N3.frac (251237295995338751911038428979397907824061653019431) (1758613265933544553564825996476468016928049543078557) := rfl
  have hInt19 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1758613265933544553564825996476468016928049543078557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1200638083358489482204885194037561955451716012388024784215047221543977667571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167026057553263411881 : Int) * (251237295995338751911038428979397907824061653019431 : Int) * (1200638083358489482204885194037561955451716012388024784215047221543977667571 : Int) = (5994739294349103669305682760368670997250036966941599875770594378465673 : Int) * 4779030584105134907146921 * 1758613265933544553564825996476468016928049543078557 := rfl
  have hBridge23 : ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH3) = N3.frac (5994739294349103669305682760368670997250036966941599875770594378465673) (1200638083358489482204885194037561955451716012388024784215047221543977667571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1200638083358489482204885194037561955451716012388024784215047221543977667571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6003190416792447411024425970187809777258580061940123921075236107719888337855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1200638083358489482204885194037561955451716012388024784215047221543977667571 + (5994739294349103669305682760368670997250036966941599875770594378465673 : Int) * 5) * (6003190416792447411024425970187809777258580061940123921075236107719888337855 : Int) = (1200668057054961227723231722451363798806702262572859492214426074515869995936 : Int) * 5 * 1200638083358489482204885194037561955451716012388024784215047221543977667571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH3)) = N3.frac (1200668057054961227723231722451363798806702262572859492214426074515869995936) (6003190416792447411024425970187809777258580061940123921075236107719888337855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6003190416792447411024425970187809777258580061940123921075236107719888337855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6003190416792447411024425970187809777258580061940123921075236107719888337855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1200668057054961227723231722451363798806702262572859492214426074515869995936 : Int) * 6003190416792447411024425970187809777258580061940123921075236107719888337855 = (1200668057054961227723231722451363798806702262572859492214426074515869995936 : Int) * 6003190416792447411024425970187809777258580061940123921075236107719888337855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH3)) = q11EdgeS004G020082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 2 3 q11EdgeS004G020082F03LogH3 q11EdgeS004G020082F03LogH2 q11EdgeS004G020082F03LogH3_exact hBridge32
theorem q11EdgeS004G020082F03LogH1_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 1 5 = q11EdgeS004G020082F03LogH1 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH1 = N3.frac (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303) (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F03LogH2 = N3.frac (1200668057054961227723231722451363798806702262572859492214426074515869995936) (6003190416792447411024425970187809777258580061940123921075236107719888337855) := rfl
  have hInt19 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6003190416792447411024425970187809777258580061940123921075236107719888337855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28689430604057958224552110418657422114672181633856201325617292533105490106470437163953083718970994455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167026057553263411881 : Int) * (1200668057054961227723231722451363798806702262572859492214426074515869995936 : Int) * (28689430604057958224552110418657422114672181633856201325617292533105490106470437163953083718970994455 : Int) = (200542852000026911937249503486693457918238748499888726400780357757344475380695883584588964115616 : Int) * 4779030584105134907146921 * 6003190416792447411024425970187809777258580061940123921075236107719888337855 := rfl
  have hBridge23 : ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH2) = N3.frac (200542852000026911937249503486693457918238748499888726400780357757344475380695883584588964115616) (28689430604057958224552110418657422114672181633856201325617292533105490106470437163953083718970994455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28689430604057958224552110418657422114672181633856201325617292533105490106470437163953083718970994455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28689430604057958224552110418657422114672181633856201325617292533105490106470437163953083718970994455 + (200542852000026911937249503486693457918238748499888726400780357757344475380695883584588964115616 : Int) * 3) * (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 : Int) = (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303 : Int) * 3 * 28689430604057958224552110418657422114672181633856201325617292533105490106470437163953083718970994455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH2)) = N3.frac (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303) (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303 : Int) * 86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 = (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303 : Int) * 86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH2)) = q11EdgeS004G020082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 1 4 q11EdgeS004G020082F03LogH2 q11EdgeS004G020082F03LogH1 q11EdgeS004G020082F03LogH2_exact hBridge32
theorem q11EdgeS004G020082F03LogH0_exact : hsum (q11EdgeS004G020082F03LogY ^ 2) 0 6 = q11EdgeS004G020082F03LogH0 := by
  have hBridge1 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt2 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge6 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge8 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F03LogH0 = N3.frac (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036) (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F03LogH1 = N3.frac (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303) (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365) := rfl
  have hInt19 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167026057553263411881 : Int) * (28690032232613958305287922167167882195045936350101700991796494874178762139896579251603837485863341303 : Int) * (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) = (1597327658296520459628835434811072880782500608194214975411461699105933366357559256537243323518533269155576528400189406981 : Int) * 4779030584105134907146921 * 86068291812173874673656331255972266344016544901568603976851877599316470319411311491859251156912983365 := rfl
  have hBridge23 : ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH1) = N3.frac (1597327658296520459628835434811072880782500608194214975411461699105933366357559256537243323518533269155576528400189406981) (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 + (1597327658296520459628835434811072880782500608194214975411461699105933366357559256537243323518533269155576528400189406981 : Int) * 1) * (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) = (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036 : Int) * 1 * 137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH1)) = N3.frac (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036) (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036 : Int) * 137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 = (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036 : Int) * 137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F03LogY ^ 2) * q11EdgeS004G020082F03LogH1)) = q11EdgeS004G020082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 0 5 q11EdgeS004G020082F03LogH1 q11EdgeS004G020082F03LogH0 q11EdgeS004G020082F03LogH1_exact hBridge32
theorem q11EdgeS004G020082F03LogP0_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F03LogP0 := by
  have hBridge1 : q11EdgeS004G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082F03LogP1_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F03LogP1 := by
  have hBridge1 : q11EdgeS004G020082F03LogP1 = N3.frac (167026057553263411881) (4779030584105134907146921) := rfl
  have hBridge2 : q11EdgeS004G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt4 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge8 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge10 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (167026057553263411881 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 1 * 4779030584105134907146921 := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogP0 * (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167026057553263411881 : Int) * 4779030584105134907146921 = (167026057553263411881 : Int) * 4779030584105134907146921 := rfl
  have hBridge19 : (q11EdgeS004G020082F03LogP0 * (q11EdgeS004G020082F03LogY ^ 2)) = q11EdgeS004G020082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 0 q11EdgeS004G020082F03LogP0 q11EdgeS004G020082F03LogP1 q11EdgeS004G020082F03LogP0_exact hBridge19
theorem q11EdgeS004G020082F03LogP2_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F03LogP2 := by
  have hBridge1 : q11EdgeS004G020082F03LogP2 = N3.frac (27897703901786061643801169360205051958161) (22839133323812266929413324629564519700364279780241) := rfl
  have hBridge2 : q11EdgeS004G020082F03LogP1 = N3.frac (167026057553263411881) (4779030584105134907146921) := rfl
  have hBridge3 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt4 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge8 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge10 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge9.trans hBridge8
  have hInt11 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22839133323812266929413324629564519700364279780241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167026057553263411881 : Int) * (167026057553263411881 : Int) * (22839133323812266929413324629564519700364279780241 : Int) = (27897703901786061643801169360205051958161 : Int) * 4779030584105134907146921 * 4779030584105134907146921 := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogP1 * (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (27897703901786061643801169360205051958161) (22839133323812266929413324629564519700364279780241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22839133323812266929413324629564519700364279780241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22839133323812266929413324629564519700364279780241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27897703901786061643801169360205051958161 : Int) * 22839133323812266929413324629564519700364279780241 = (27897703901786061643801169360205051958161 : Int) * 22839133323812266929413324629564519700364279780241 := rfl
  have hBridge19 : (q11EdgeS004G020082F03LogP1 * (q11EdgeS004G020082F03LogY ^ 2)) = q11EdgeS004G020082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 1 q11EdgeS004G020082F03LogP1 q11EdgeS004G020082F03LogP2 q11EdgeS004G020082F03LogP1_exact hBridge19
theorem q11EdgeS004G020082F03LogP3_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F03LogP3 := by
  have hBridge1 : q11EdgeS004G020082F03LogP3 = N3.frac (4659643497503619978271090405003484814256325713322034922310841) (109148916668953589291353199457960177768337819308002253110458838322179787961) := rfl
  have hBridge2 : q11EdgeS004G020082F03LogP2 = N3.frac (27897703901786061643801169360205051958161) (22839133323812266929413324629564519700364279780241) := rfl
  have hBridge3 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt4 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge8 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge10 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge9.trans hBridge8
  have hInt11 : (22839133323812266929413324629564519700364279780241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109148916668953589291353199457960177768337819308002253110458838322179787961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27897703901786061643801169360205051958161 : Int) * (167026057553263411881 : Int) * (109148916668953589291353199457960177768337819308002253110458838322179787961 : Int) = (4659643497503619978271090405003484814256325713322034922310841 : Int) * 22839133323812266929413324629564519700364279780241 * 4779030584105134907146921 := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogP2 * (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (4659643497503619978271090405003484814256325713322034922310841) (109148916668953589291353199457960177768337819308002253110458838322179787961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109148916668953589291353199457960177768337819308002253110458838322179787961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109148916668953589291353199457960177768337819308002253110458838322179787961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4659643497503619978271090405003484814256325713322034922310841 : Int) * 109148916668953589291353199457960177768337819308002253110458838322179787961 = (4659643497503619978271090405003484814256325713322034922310841 : Int) * 109148916668953589291353199457960177768337819308002253110458838322179787961 := rfl
  have hBridge19 : (q11EdgeS004G020082F03LogP2 * (q11EdgeS004G020082F03LogY ^ 2)) = q11EdgeS004G020082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 2 q11EdgeS004G020082F03LogP2 q11EdgeS004G020082F03LogP3 q11EdgeS004G020082F03LogP2_exact hBridge19
theorem q11EdgeS004G020082F03LogP4_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F03LogP4 := by
  have hBridge1 : q11EdgeS004G020082F03LogP4 = N3.frac (778281882991729247775014602764963700803041593234118178129261236599465660494501921) (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081) := rfl
  have hBridge2 : q11EdgeS004G020082F03LogP3 = N3.frac (4659643497503619978271090405003484814256325713322034922310841) (109148916668953589291353199457960177768337819308002253110458838322179787961) := rfl
  have hBridge3 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt4 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge8 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge10 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge9.trans hBridge8
  have hInt11 : (109148916668953589291353199457960177768337819308002253110458838322179787961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659643497503619978271090405003484814256325713322034922310841 : Int) * (167026057553263411881 : Int) * (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 : Int) = (778281882991729247775014602764963700803041593234118178129261236599465660494501921 : Int) * 109148916668953589291353199457960177768337819308002253110458838322179787961 * 4779030584105134907146921 := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogP3 * (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (778281882991729247775014602764963700803041593234118178129261236599465660494501921) (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (778281882991729247775014602764963700803041593234118178129261236599465660494501921 : Int) * 521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 = (778281882991729247775014602764963700803041593234118178129261236599465660494501921 : Int) * 521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 := rfl
  have hBridge19 : (q11EdgeS004G020082F03LogP3 * (q11EdgeS004G020082F03LogY ^ 2)) = q11EdgeS004G020082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 3 q11EdgeS004G020082F03LogP3 q11EdgeS004G020082F03LogP4 q11EdgeS004G020082F03LogP3_exact hBridge19
theorem q11EdgeS004G020082F03LogP5_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F03LogP5 := by
  have hBridge1 : q11EdgeS004G020082F03LogP5 = N3.frac (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401) (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601) := rfl
  have hBridge2 : q11EdgeS004G020082F03LogP4 = N3.frac (778281882991729247775014602764963700803041593234118178129261236599465660494501921) (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081) := rfl
  have hBridge3 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt4 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge8 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge10 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge9.trans hBridge8
  have hInt11 : (521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (778281882991729247775014602764963700803041593234118178129261236599465660494501921 : Int) * (167026057553263411881 : Int) * (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 : Int) = (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401 : Int) * 521626010982871967719129280339225856630403302433749115011223500601918001935826130253692431254018081 * 4779030584105134907146921 := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogP4 * (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401) (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401 : Int) * 2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 = (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401 : Int) * 2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 := rfl
  have hBridge19 : (q11EdgeS004G020082F03LogP4 * (q11EdgeS004G020082F03LogY ^ 2)) = q11EdgeS004G020082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 4 q11EdgeS004G020082F03LogP4 q11EdgeS004G020082F03LogP5 q11EdgeS004G020082F03LogP4_exact hBridge19
theorem q11EdgeS004G020082F03LogP6_exact : (q11EdgeS004G020082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F03LogP6 := by
  have hBridge1 : q11EdgeS004G020082F03LogP6 = N3.frac (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281) (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521) := rfl
  have hBridge2 : q11EdgeS004G020082F03LogP5 = N3.frac (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401) (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601) := rfl
  have hBridge3 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hInt4 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge8 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge10 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge9.trans hBridge8
  have hInt11 : (2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129993354581238789856610059545435391683601484358299888620016529120311623182274887590240823454168723401 : Int) * (167026057553263411881 : Int) * (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 : Int) = (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281 : Int) * 2492866659951906136116082590669742455099000198471040841077431183101014680730045342875847102827075233037487134014525057478601 * 4779030584105134907146921 := rfl
  have hBridge15 : (q11EdgeS004G020082F03LogP5 * (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281) (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281 : Int) * 11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 = (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281 : Int) * 11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 := rfl
  have hBridge19 : (q11EdgeS004G020082F03LogP5 * (q11EdgeS004G020082F03LogY ^ 2)) = q11EdgeS004G020082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03LogY ^ 2) 5 q11EdgeS004G020082F03LogP5 q11EdgeS004G020082F03LogP6 q11EdgeS004G020082F03LogP5_exact hBridge19
def q11EdgeS004G020082F03LogPositive : QI := ⟨((949404128161 : Rat) / 274877906944), ((1898808256323 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082F03LogPositive_exact : logPos q11EdgeS004G020082F03LogArgument q11EdgeS004G020082F03LogK = q11EdgeS004G020082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082F03LogArgument q11EdgeS004G020082F03LogK q11EdgeS004G020082F03LogDown q11EdgeS004G020082F03LogUp q11EdgeS004G020082F03LogY q11EdgeS004G020082F03LogH0 q11EdgeS004G020082F03LogP6 q11EdgeS004G020082F03LogPositive
    q11EdgeS004G020082F03LogDown_exact q11EdgeS004G020082F03LogUp_exact q11EdgeS004G020082F03LogY_exact q11EdgeS004G020082F03LogH0_exact q11EdgeS004G020082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F03LogDown = N3.frac (1086587771635) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082F03LogUp = N3.frac (271646942909) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G020082F03LogY = N3.frac (-12923856141) (2186099399411) := rfl
  have hBridge7 : q11EdgeS004G020082F03LogH0 = N3.frac (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036) (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055) := rfl
  have hBridge8 : q11EdgeS004G020082F03LogP6 = N3.frac (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281) (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086587771635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086587771634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186099399411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186099399410 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12923856141 : Int) * 1 < (0 : Int) * 2186099399411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12923856140 rfl
  have hBridge16 : q11EdgeS004G020082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082F03LogY) = N3.frac (12923856141) (2186099399411) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12923856141) (2186099399411))
  have hInt18 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12923856141 : Int) * (137109263625013134006844171322270646103325793416515440474234126532254913373518851417428127898812656350330947947327278350730036 : Int) * (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) = (-1771980398688113913140008979573383579706504775769730446194250668455653696779774634670395065171203375381747269011416990849898727591751076 : Int) * 2186099399411 * 137107666297354837486384542486835835030445010915907246259258715070555807440152493858171590655489137817061792370798878161323055 := rfl
  have hBridge22 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0) = N3.frac (-1771980398688113913140008979573383579706504775769730446194250668455653696779774634670395065171203375381747269011416990849898727591751076) (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1771980398688113913140008979573383579706504775769730446194250668455653696779774634670395065171203375381747269011416990849898727591751076 : Int) * (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) = (-3543960797376227826280017959146767159413009551539460892388501336911307393559549269340790130342406750763494538022833981699797455183502152 : Int) * 1 * 299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) = N3.frac (-3543960797376227826280017959146767159413009551539460892388501336911307393559549269340790130342406750763494538022833981699797455183502152) (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26044064611365849244616903591631043631621198686711304228222102806289942545503365422952677766308273436761580062682715817933078632138383416221967044637927390800131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12923856141 : Int) * (21712277523827768122673968500060942125856704234232975693729582392283958683124166944082775493385306345097015398475426127281 : Int) * (26044064611365849244616903591631043631621198686711304228222102806289942545503365422952677766308273436761580062682715817933078632138383416221967044637927390800131 : Int) = (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * 2186099399411 * 11913486010006174698419724413720739922120062107349748510726961765374494419288044558227012006454959691477684555863778207586006380316714406594920537521 := rfl
  have hBridge32 : ((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) = N3.frac (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621) (26044064611365849244616903591631043631621198686711304228222102806289942545503365422952677766308273436761580062682715817933078632138383416221967044637927390800131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186099399411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12923856141 : Int) * (-12923856141 : Int) * (4779030584105134907146921 : Int) = (167026057553263411881 : Int) * 2186099399411 * 2186099399411 := rfl
  have hBridge37 : (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) = N3.frac (167026057553263411881) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082F03LogY ^ 2) = (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogY) := pow_two q11EdgeS004G020082F03LogY
  have hBridge39 : (q11EdgeS004G020082F03LogY ^ 2) = N3.frac (167026057553263411881) (4779030584105134907146921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4779030584105134907146921 - (167026057553263411881 : Int) * 1) * (4779030584105134907146921 : Int) = (4778863558047581643735040 : Int) * 1 * 4779030584105134907146921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2)) = N3.frac (4778863558047581643735040) (4779030584105134907146921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26044064611365849244616903591631043631621198686711304228222102806289942545503365422952677766308273436761580062682715817933078632138383416221967044637927390800131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4779030584105134907146921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26043154377091733704486259558996331422259500594965032349168170296113306200962403963672949698339686512246763227140588085720444610792640825396547079441583901245440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4778863558047581643735040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * 4779030584105134907146921 * (26043154377091733704486259558996331422259500594965032349168170296113306200962403963672949698339686512246763227140588085720444610792640825396547079441583901245440 : Int) = (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * 26044064611365849244616903591631043631621198686711304228222102806289942545503365422952677766308273436761580062682715817933078632138383416221967044637927390800131 * (4778863558047581643735040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))) = N3.frac (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621) (26043154377091733704486259558996331422259500594965032349168170296113306200962403963672949698339686512246763227140588085720444610792640825396547079441583901245440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26043154377091733704486259558996331422259500594965032349168170296113306200962403963672949698339686512246763227140588085720444610792640825396547079441583901245440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * (13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 : Int) = (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * 1 * 26043154377091733704486259558996331422259500594965032349168170296113306200962403963672949698339686512246763227140588085720444610792640825396547079441583901245440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2)))) = N3.frac (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621) (13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G020082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G020082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271646942909 : Int) * 1099511627776 - (1086587771635 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082F03LogUp - q11EdgeS004G020082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086587771635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086587771635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086587771635 : Int) = (1 : Int) * 1099511627776 * (1086587771635 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082F03LogUp - q11EdgeS004G020082F03LogDown) / q11EdgeS004G020082F03LogDown) = N3.frac (1) (1086587771635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3543960797376227826280017959146767159413009551539460892388501336911307393559549269340790130342406750763494538022833981699797455183502152 : Int) * 13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 - (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * 299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605) * (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 : Int) = (-1693610510573050465458683651303886131888053771387224710593229612098224741287425446775731484128338924818828215050913990362737198374870486942024761553604110089439 : Int) * 299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 * 13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) = N3.frac (-1693610510573050465458683651303886131888053771387224710593229612098224741287425446775731484128338924818828215050913990362737198374870486942024761553604110089439) (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1693610510573050465458683651303886131888053771387224710593229612098224741287425446775731484128338924818828215050913990362737198374870486942024761553604110089439 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920) * (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 : Int) = (9436210876408798852576102652810816412326521092385841434603491952339777244718967467985823105132469187332532901152637615034989767081126820247107431144132655048238325653318528989 : Int) * 143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogK : Rat) * L2.lo)) = N3.frac (9436210876408798852576102652810816412326521092385841434603491952339777244718967467985823105132469187332532901152637615034989767081126820247107431144132655048238325653318528989) (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3543960797376227826280017959146767159413009551539460892388501336911307393559549269340790130342406750763494538022833981699797455183502152 : Int) * 13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 + (280606351211417774878544009140353165767498761903612545344110798593884510442684538025793381672511996287248327698358197992652399482621 : Int) * 299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605) * (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 : Int) = (-1693610510573050465458683645130546405236862724059256509505459965213251979407949449205293915062879695079768378483459593567473280055407277578144405715251321471777 : Int) * 299730986947291216366940757220265831333808513263326170073548353413809625134875532149602780546547343992312991890478609362740894504647720605 * 13021577188545866852243129779498165711129750297482516174584085148056653100481201981836474849169843256123381613570294042860222305396320412698273539720791950622720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) = N3.frac (-1693610510573050465458683645130546405236862724059256509505459965213251979407949449205293915062879695079768378483459593567473280055407277578144405715251321471777) (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086587771635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28647469814800907074934885514895964564485450654461535584084987325724636821058644360040244668173655163471439549854646894292489071871904907936201787385742291369984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1693610510573050465458683645130546405236862724059256509505459965213251979407949449205293915062879695079768378483459593567473280055407277578144405715251321471777 : Int) * 1086587771635 + (1 : Int) * 143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920) * (28647469814800907074934885514895964564485450654461535584084987325724636821058644360040244668173655163471439549854646894292489071871904907936201787385742291369984 : Int) = (-338722102088245476663470875072387517456603544077029728809920293604123438465408902045104914220498821128709677526320920941912830147390569518690680464662135852397 : Int) * 143237349074004535374674427574479822822427253272307677920424936628623184105293221800201223340868275817357197749273234471462445359359524539681008936928711456849920 * 1086587771635 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogUp - q11EdgeS004G020082F03LogDown) / q11EdgeS004G020082F03LogDown)) = N3.frac (-338722102088245476663470875072387517456603544077029728809920293604123438465408902045104914220498821128709677526320920941912830147390569518690680464662135852397) (28647469814800907074934885514895964564485450654461535584084987325724636821058644360040244668173655163471439549854646894292489071871904907936201787385742291369984) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28647469814800907074934885514895964564485450654461535584084987325724636821058644360040244668173655163471439549854646894292489071871904907936201787385742291369984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-338722102088245476663470875072387517456603544077029728809920293604123438465408902045104914220498821128709677526320920941912830147390569518690680464662135852397 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 28647469814800907074934885514895964564485450654461535584084987325724636821058644360040244668173655163471439549854646894292489071871904907936201787385742291369984) * (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 : Int) = (9436210876411313178344716773700708441544782967326226779693514314294259245805441040138787178953581074848102319947720675580719576582475006963299363555843223543528300718256951331 : Int) * 28647469814800907074934885514895964564485450654461535584084987325724636821058644360040244668173655163471439549854646894292489071871904907936201787385742291369984 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogUp - q11EdgeS004G020082F03LogDown) / q11EdgeS004G020082F03LogDown)) + ((q11EdgeS004G020082F03LogK : Rat) * L2.hi)) = N3.frac (9436210876411313178344716773700708441544782967326226779693514314294259245805441040138787178953581074848102319947720675580719576582475006963299363555843223543528300718256951331) (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3797616512644 : Int) * 2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 ≤ (9436210876408798852576102652810816412326521092385841434603491952339777244718967467985823105132469187332532901152637615034989767081126820247107431144132655048238325653318528989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 838090023318478745893157869543971982411653667589154801149035322076464185692875301966597618052850962601908300391865073348731043216950987463340525336081790669034464917233598464 rfl
  have hInt115 : (9436210876408798852576102652810816412326521092385841434603491952339777244718967467985823105132469187332532901152637615034989767081126820247107431144132655048238325653318528989 : Int) * 1099511627776 < ((3797616512644 : Int)+1) * 2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893945595921414888419937749170929423350584897327602361334655638399899646881839774483773615713099732766995770448459985997705368819172756350765632671133927730965535082766401535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogK : Rat) * L2.lo))) = N3.frac (3797616512644) 1099511627776 := root129_rdn_cert (3797616512644 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3797616512646 : Int)-1) * 2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 < (9436210876411313178344716773700708441544782967326226779693514314294259245805441040138787178953581074848102319947720675580719576582475006963299363555843223543528300718256951331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870584822686639502844492961487937477794248843298374087478102195082458206629073895815186060754444470141028715310885744716030274046998985688094938167489545053930519375019769855 rfl
  have hInt119 : (9436210876411313178344716773700708441544782967326226779693514314294259245805441040138787178953581074848102319947720675580719576582475006963299363555843223543528300718256951331 : Int) * 1099511627776 ≤ (3797616512646 : Int) * 2732035619239893634313095618714901405762238564916757162483690960476363832574715076450371233765950695368904070840325059346436412036123743814106158007215718400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1861450796553254131468602657226963927967989721618383075005588765393905625945641180635185173011506225227875355529439314630406137989124758126011219839726173346069480624980230144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogUp - q11EdgeS004G020082F03LogDown) / q11EdgeS004G020082F03LogDown)) + ((q11EdgeS004G020082F03LogK : Rat) * L2.hi))) = N3.frac (3797616512646) 1099511627776 := root129_rup_cert (3797616512646 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082F03LogPositive.lo = N3.frac (949404128161) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G020082F03LogPositive.hi = N3.frac (1898808256323) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3797616512644 : Int) * 274877906944 = (949404128161 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogK : Rat) * L2.lo))) = q11EdgeS004G020082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3797616512646 : Int) * 549755813888 = (1898808256323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082F03LogY * q11EdgeS004G020082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F03LogY) * q11EdgeS004G020082F03LogP6) / ((1 : Rat) - (q11EdgeS004G020082F03LogY ^ 2))))) + ((q11EdgeS004G020082F03LogUp - q11EdgeS004G020082F03LogDown) / q11EdgeS004G020082F03LogDown)) + ((q11EdgeS004G020082F03LogK : Rat) * L2.hi))) = q11EdgeS004G020082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082F03LogValue : QI := ⟨((949404128161 : Rat) / 274877906944), ((1898808256323 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082F03LogValue_exact : logI q11EdgeS004G020082F03LogArgument = q11EdgeS004G020082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082F03LogArgument q11EdgeS004G020082F03LogK q11EdgeS004G020082F03LogPositive q11EdgeS004G020082F03LogValue q11EdgeS004G020082F03LogK_exact q11EdgeS004G020082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F03LogArgument = N3.frac (1048351830078854585925935817138487564292422521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (1048351830078854585925935817138487564292422521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048351830078854585925935817138487564292422520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F03LogPositive.lo = N3.frac (949404128161) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G020082F03LogPositive.hi = N3.frac (1898808256323) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G020082F03LogValue.lo = N3.frac (949404128161) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G020082F03LogValue.hi = N3.frac (1898808256323) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (949404128161 : Int) * 274877906944 = (949404128161 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G020082F03LogPositive.lo = q11EdgeS004G020082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1898808256323 : Int) * 549755813888 = (1898808256323 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G020082F03LogPositive.hi = q11EdgeS004G020082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082F03AtanMagnitude : Rat := ((10690003613480767700263 : Rat) / 1485718485850000000000)
def q11EdgeS004G020082F03AtanReduced : Rat := ((1485718485850000000000 : Rat) / 10690003613480767700263)
def q11EdgeS004G020082F03AtanRatio : Rat := ((-4747129670080767700263 : Rat) / 44245732939773070801052)
def q11EdgeS004G020082F03AtanDown : Rat := ((-29491681593 : Rat) / 274877906944)
def q11EdgeS004G020082F03AtanUp : Rat := ((-117966726371 : Rat) / 1099511627776)
def q11EdgeS004G020082F03AtanIndex : Nat := 1
theorem q11EdgeS004G020082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082F03AtanArgument = q11EdgeS004G020082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082F03AtanArgument = N3.frac (10690003613480767700263) (1485718485850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (0 : Int) * 1485718485850000000000 ≤ (10690003613480767700263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10690003613480767700263 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082F03AtanMagnitude = N3.frac (10690003613480767700263) (1485718485850000000000) := rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10690003613480767700263 : Int) * 1485718485850000000000 = (10690003613480767700263 : Int) * 1485718485850000000000 := rfl
  have hBridge11 : q11EdgeS004G020082F03AtanArgument = q11EdgeS004G020082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082F03AtanMagnitude = q11EdgeS004G020082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G020082F03AtanMagnitude = N3.frac (10690003613480767700263) (1485718485850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (1 : Int) * 1485718485850000000000 < (10690003613480767700263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9204285127630767700262 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1485718485850000000000 * (10690003613480767700263 : Int) = (1485718485850000000000 : Int) * 1 * (10690003613480767700263 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082F03AtanMagnitude) = N3.frac (1485718485850000000000) (10690003613480767700263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082F03AtanReduced = N3.frac (1485718485850000000000) (10690003613480767700263) := rfl
  have hInt14 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1485718485850000000000 : Int) * 10690003613480767700263 = (1485718485850000000000 : Int) * 10690003613480767700263 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082F03AtanMagnitude) = q11EdgeS004G020082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082F03AtanIndex_exact : atIdx q11EdgeS004G020082F03AtanReduced = q11EdgeS004G020082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G020082F03AtanReduced = N3.frac (1485718485850000000000) (10690003613480767700263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10690003613480767700263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10690003613480767700262 rfl
  have hInt12 : (1 : Int) * 10690003613480767700263 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195744273319232299737 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10690003613480767700263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10690003613480767700262 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1485718485850000000000 : Int) * 8 < (3 : Int) * 10690003613480767700263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20184262953642303100788 rfl
  have hBridge25 : q11EdgeS004G020082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G020082F03AtanIndex]
theorem q11EdgeS004G020082F03AtanRatio_exact : (q11EdgeS004G020082F03AtanReduced - (q11EdgeS004G020082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082F03AtanReduced * ((q11EdgeS004G020082F03AtanIndex : Rat) / 4)) = q11EdgeS004G020082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G020082F03AtanReduced = N3.frac (1485718485850000000000) (10690003613480767700263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G020082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G020082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42760014453923070801052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1485718485850000000000 : Int) * 4 - (1 : Int) * 10690003613480767700263) * (42760014453923070801052 : Int) = (-4747129670080767700263 : Int) * 10690003613480767700263 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082F03AtanReduced - ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4747129670080767700263) (42760014453923070801052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485718485850000000000 : Int) * (1 : Int) * (10690003613480767700263 : Int) = (371429621462500000000 : Int) * 10690003613480767700263 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082F03AtanReduced * ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (371429621462500000000) (10690003613480767700263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10690003613480767700263 + (371429621462500000000 : Int) * 1) * (10690003613480767700263 : Int) = (11061433234943267700263 : Int) * 1 * 10690003613480767700263 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082F03AtanReduced * ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11061433234943267700263) (10690003613480767700263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42760014453923070801052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10690003613480767700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44245732939773070801052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11061433234943267700263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4747129670080767700263 : Int) * 10690003613480767700263 * (44245732939773070801052 : Int) = (-4747129670080767700263 : Int) * 42760014453923070801052 * (11061433234943267700263 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F03AtanReduced - ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F03AtanReduced * ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4747129670080767700263) (44245732939773070801052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082F03AtanRatio = N3.frac (-4747129670080767700263) (44245732939773070801052) := rfl
  have hInt35 : (44245732939773070801052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44245732939773070801052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4747129670080767700263 : Int) * 44245732939773070801052 = (-4747129670080767700263 : Int) * 44245732939773070801052 := rfl
  have hBridge38 : ((q11EdgeS004G020082F03AtanReduced - ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F03AtanReduced * ((q11EdgeS004G020082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082F03AtanDown_exact : rdn q11EdgeS004G020082F03AtanRatio = q11EdgeS004G020082F03AtanDown := by
  have hBridge1 : q11EdgeS004G020082F03AtanRatio = N3.frac (-4747129670080767700263) (44245732939773070801052) := rfl
  have hInt2 : 0 < (44245732939773070801052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117966726372 : Int) * 44245732939773070801052 ≤ (-4747129670080767700263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20546259453988940438256 rfl
  have hInt4 : (-4747129670080767700263 : Int) * 1099511627776 < ((-117966726372 : Int)+1) * 44245732939773070801052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23699473485784130362795 rfl
  have hBridge5 : (rdn q11EdgeS004G020082F03AtanRatio) = N3.frac (-117966726372) 1099511627776 := root129_rdn_cert (-117966726372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117966726372 : Int) * 274877906944 = (-29491681593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082F03AtanRatio) = q11EdgeS004G020082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082F03AtanUp_exact : rup q11EdgeS004G020082F03AtanRatio = q11EdgeS004G020082F03AtanUp := by
  have hBridge1 : q11EdgeS004G020082F03AtanRatio = N3.frac (-4747129670080767700263) (44245732939773070801052) := rfl
  have hInt2 : 0 < (44245732939773070801052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117966726371 : Int)-1) * 44245732939773070801052 < (-4747129670080767700263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20546259453988940438255 rfl
  have hInt4 : (-4747129670080767700263 : Int) * 1099511627776 ≤ (-117966726371 : Int) * 44245732939773070801052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23699473485784130362796 rfl
  have hBridge5 : (rup q11EdgeS004G020082F03AtanRatio) = N3.frac (-117966726371) 1099511627776 := root129_rup_cert (-117966726371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F03AtanUp = N3.frac (-117966726371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117966726371 : Int) * 1099511627776 = (-117966726371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082F03AtanRatio) = q11EdgeS004G020082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082F03AtanH0 : Rat := ((85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327 : Rat) / (35 * 2 ^ 380))
def q11EdgeS004G020082F03AtanH1 : Rat := ((1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651 : Rat) / (105 * 2 ^ 304))
def q11EdgeS004G020082F03AtanH2 : Rat := ((2994906976136535021687663169802802904218138332513431920022525921662247 : Rat) / (35 * 2 ^ 228))
def q11EdgeS004G020082F03AtanH3 : Rat := ((5658358826429957661727218327918925905773816661 : Rat) / (7 * 2 ^ 152))
def q11EdgeS004G020082F03AtanH4 : Rat := ((74846242494219227495605 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G020082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F03AtanP1 : Rat := ((869759283182895017649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G020082F03AtanP2 : Rat := ((756481210682823367862783758814828021487201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G020082F03AtanP3 : Rat := ((657956555544821037226951911657243204715725065749684378122610449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G020082F03AtanP4 : Rat := ((572263822116150195540475295372653047391197036776741198120342759963462494555806814401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G020082F03AtanP5 : Rat := ((497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G020082F03AtanP6 : Rat := ((432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G020082F03AtanH6_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 6 0 = q11EdgeS004G020082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082F03AtanH5_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 5 1 = q11EdgeS004G020082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-869759283182895017649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH6)) = q11EdgeS004G020082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F03AtanDown ^ 2) 5 0 q11EdgeS004G020082F03AtanH6 q11EdgeS004G020082F03AtanH5 q11EdgeS004G020082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_826b35deda1c8cb6 : q11EdgeS004G020082F03AtanH4 = N3.frac (74846242494219227495605) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanH4_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 4 2 = q11EdgeS004G020082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH4 = N3.frac (74846242494219227495605) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_826b35deda1c8cb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-869759283182895017649 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-79069025743899547059 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH5) = N3.frac (-79069025743899547059) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-79069025743899547059 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (74846242494219227495605 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH5)) = N3.frac (74846242494219227495605) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (74846242494219227495605 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (74846242494219227495605 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH5)) = q11EdgeS004G020082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F03AtanDown ^ 2) 4 1 q11EdgeS004G020082F03AtanH5 q11EdgeS004G020082F03AtanH4 q11EdgeS004G020082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_88ac2a996e4df18b : q11EdgeS004G020082F03AtanH3 = N3.frac (5658358826429957661727218327918925905773816661) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanH3_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 3 3 = q11EdgeS004G020082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH3 = N3.frac (5658358826429957661727218327918925905773816661) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_88ac2a996e4df18b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F03AtanH4 = N3.frac (74846242494219227495605) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_826b35deda1c8cb6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-869759283182895017649 : Int) * (74846242494219227495605 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-7233134913411694643703649982722091393881405 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH4) = N3.frac (-7233134913411694643703649982722091393881405) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-7233134913411694643703649982722091393881405 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5658358826429957661727218327918925905773816661 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH4)) = N3.frac (5658358826429957661727218327918925905773816661) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5658358826429957661727218327918925905773816661 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5658358826429957661727218327918925905773816661 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH4)) = q11EdgeS004G020082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F03AtanDown ^ 2) 3 2 q11EdgeS004G020082F03AtanH4 q11EdgeS004G020082F03AtanH3 q11EdgeS004G020082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bef709efb60ca7f5 : q11EdgeS004G020082F03AtanH2 = N3.frac (2994906976136535021687663169802802904218138332513431920022525921662247) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanH2_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 2 4 = q11EdgeS004G020082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH2 = N3.frac (2994906976136535021687663169802802904218138332513431920022525921662247) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bef709efb60ca7f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F03AtanH3 = N3.frac (5658358826429957661727218327918925905773816661) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_88ac2a996e4df18b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-869759283182895017649 : Int) * (5658358826429957661727218327918925905773816661 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-4921410116867327063008503988679146245844368562222439572215685249989 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH3) = N3.frac (-4921410116867327063008503988679146245844368562222439572215685249989) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-4921410116867327063008503988679146245844368562222439572215685249989 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (2994906976136535021687663169802802904218138332513431920022525921662247 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH3)) = N3.frac (2994906976136535021687663169802802904218138332513431920022525921662247) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (2994906976136535021687663169802802904218138332513431920022525921662247 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (2994906976136535021687663169802802904218138332513431920022525921662247 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH3)) = q11EdgeS004G020082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F03AtanDown ^ 2) 2 3 q11EdgeS004G020082F03AtanH3 q11EdgeS004G020082F03AtanH2 q11EdgeS004G020082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7433451dbb927f2 : q11EdgeS004G020082F03AtanH1 = N3.frac (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanH1_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 1 5 = q11EdgeS004G020082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH1 = N3.frac (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c7433451dbb927f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F03AtanH2 = N3.frac (2994906976136535021687663169802802904218138332513431920022525921662247) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bef709efb60ca7f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-869759283182895017649 : Int) * (2994906976136535021687663169802802904218138332513431920022525921662247 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-2604848144763964374825056163138464858569736592698343001499073051015949953808877656481997303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH2) = N3.frac (-2604848144763964374825056163138464858569736592698343001499073051015949953808877656481997303) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-2604848144763964374825056163138464858569736592698343001499073051015949953808877656481997303 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH2)) = N3.frac (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH2)) = q11EdgeS004G020082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F03AtanDown ^ 2) 1 4 q11EdgeS004G020082F03AtanH2 q11EdgeS004G020082F03AtanH1 q11EdgeS004G020082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f82296cf68d3d82 : q11EdgeS004G020082F03AtanH0 = N3.frac (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanH0_exact : hsum (-q11EdgeS004G020082F03AtanDown ^ 2) 0 6 = q11EdgeS004G020082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge8 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (-869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F03AtanH0 = N3.frac (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f82296cf68d3d82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F03AtanH1 = N3.frac (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c7433451dbb927f2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-869759283182895017649 : Int) * (1132925602313020315185854417019836375613113090674829271351741432485405678006041922493256538651 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-328457519922440712976842185085989423048855835681368668371036302007945969949322235196505409311731197317686431883833 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH1) = N3.frac (-328457519922440712976842185085989423048855835681368668371036302007945969949322235196505409311731197317686431883833) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-328457519922440712976842185085989423048855835681368668371036302007945969949322235196505409311731197317686431883833 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH1)) = N3.frac (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F03AtanDown ^ 2)) * q11EdgeS004G020082F03AtanH1)) = q11EdgeS004G020082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F03AtanDown ^ 2) 0 5 q11EdgeS004G020082F03AtanH1 q11EdgeS004G020082F03AtanH0 q11EdgeS004G020082F03AtanH1_exact hBridge33
theorem q11EdgeS004G020082F03AtanP0_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1c7d48044a7bff9 : q11EdgeS004G020082F03AtanP1 = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanP1_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP1 = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1c7d48044a7bff9
  have hBridge2 : q11EdgeS004G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge10 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (869759283182895017649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03AtanP0 * (q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (869759283182895017649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (869759283182895017649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F03AtanP0 * (q11EdgeS004G020082F03AtanDown ^ 2)) = q11EdgeS004G020082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03AtanDown ^ 2) 0 q11EdgeS004G020082F03AtanP0 q11EdgeS004G020082F03AtanP1 q11EdgeS004G020082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8efe3f992d24dc4f : q11EdgeS004G020082F03AtanP2 = N3.frac (756481210682823367862783758814828021487201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanP2_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP2 = N3.frac (756481210682823367862783758814828021487201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8efe3f992d24dc4f
  have hBridge2 : q11EdgeS004G020082F03AtanP1 = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1c7d48044a7bff9
  have hBridge3 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge10 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (869759283182895017649 : Int) * (869759283182895017649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (756481210682823367862783758814828021487201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03AtanP1 * (q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (756481210682823367862783758814828021487201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (756481210682823367862783758814828021487201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (756481210682823367862783758814828021487201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F03AtanP1 * (q11EdgeS004G020082F03AtanDown ^ 2)) = q11EdgeS004G020082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03AtanDown ^ 2) 1 q11EdgeS004G020082F03AtanP1 q11EdgeS004G020082F03AtanP2 q11EdgeS004G020082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15e035eb299f1bad : q11EdgeS004G020082F03AtanP3 = N3.frac (657956555544821037226951911657243204715725065749684378122610449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanP3_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP3 = N3.frac (657956555544821037226951911657243204715725065749684378122610449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_15e035eb299f1bad
  have hBridge2 : q11EdgeS004G020082F03AtanP2 = N3.frac (756481210682823367862783758814828021487201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8efe3f992d24dc4f
  have hBridge3 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge10 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (756481210682823367862783758814828021487201 : Int) * (869759283182895017649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (657956555544821037226951911657243204715725065749684378122610449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03AtanP2 * (q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (657956555544821037226951911657243204715725065749684378122610449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (657956555544821037226951911657243204715725065749684378122610449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (657956555544821037226951911657243204715725065749684378122610449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F03AtanP2 * (q11EdgeS004G020082F03AtanDown ^ 2)) = q11EdgeS004G020082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03AtanDown ^ 2) 2 q11EdgeS004G020082F03AtanP2 q11EdgeS004G020082F03AtanP3 q11EdgeS004G020082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1aa25f7794a9eb01 : q11EdgeS004G020082F03AtanP4 = N3.frac (572263822116150195540475295372653047391197036776741198120342759963462494555806814401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanP4_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP4 = N3.frac (572263822116150195540475295372653047391197036776741198120342759963462494555806814401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1aa25f7794a9eb01
  have hBridge2 : q11EdgeS004G020082F03AtanP3 = N3.frac (657956555544821037226951911657243204715725065749684378122610449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_15e035eb299f1bad
  have hBridge3 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge10 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (657956555544821037226951911657243204715725065749684378122610449 : Int) * (869759283182895017649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (572263822116150195540475295372653047391197036776741198120342759963462494555806814401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03AtanP3 * (q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (572263822116150195540475295372653047391197036776741198120342759963462494555806814401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (572263822116150195540475295372653047391197036776741198120342759963462494555806814401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (572263822116150195540475295372653047391197036776741198120342759963462494555806814401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F03AtanP3 * (q11EdgeS004G020082F03AtanDown ^ 2)) = q11EdgeS004G020082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03AtanDown ^ 2) 3 q11EdgeS004G020082F03AtanP3 q11EdgeS004G020082F03AtanP4 q11EdgeS004G020082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_478570c1a6f7c52a : q11EdgeS004G020082F03AtanP5 = N3.frac (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanP5_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP5 = N3.frac (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_478570c1a6f7c52a
  have hBridge2 : q11EdgeS004G020082F03AtanP4 = N3.frac (572263822116150195540475295372653047391197036776741198120342759963462494555806814401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1aa25f7794a9eb01
  have hBridge3 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge10 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (572263822116150195540475295372653047391197036776741198120342759963462494555806814401 : Int) * (869759283182895017649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03AtanP4 * (q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F03AtanP4 * (q11EdgeS004G020082F03AtanDown ^ 2)) = q11EdgeS004G020082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03AtanDown ^ 2) 4 q11EdgeS004G020082F03AtanP4 q11EdgeS004G020082F03AtanP5 q11EdgeS004G020082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b09cf7e1217a5f54 : q11EdgeS004G020082F03AtanP6 = N3.frac (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanP6_exact : (q11EdgeS004G020082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G020082F03AtanP6 = N3.frac (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b09cf7e1217a5f54
  have hBridge2 : q11EdgeS004G020082F03AtanP5 = N3.frac (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_478570c1a6f7c52a
  have hBridge3 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29491681593 : Int) * (-29491681593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (869759283182895017649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F03AtanDown ^ 2) = (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanDown) := pow_two q11EdgeS004G020082F03AtanDown
  have hBridge10 : (q11EdgeS004G020082F03AtanDown ^ 2) = N3.frac (869759283182895017649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (497731771715246538639411076923841962547762422353229671002228850122987740171696781916861688218305362363249 : Int) * (869759283182895017649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F03AtanP5 * (q11EdgeS004G020082F03AtanDown ^ 2)) = N3.frac (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F03AtanP5 * (q11EdgeS004G020082F03AtanDown ^ 2)) = q11EdgeS004G020082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F03AtanDown ^ 2) 5 q11EdgeS004G020082F03AtanP5 q11EdgeS004G020082F03AtanP6 q11EdgeS004G020082F03AtanP5_exact hBridge19
def q11EdgeS004G020082F03AtanSeries : QI := ⟨((-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403 : Rat) / (455 * 2 ^ 494)), ((-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS004G020082F03AtanShifted : QI := ⟨((306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709 : Rat) / (43392181396484375 * 2 ^ 494)), ((306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS004G020082F03AtanPositive : QI := ⟨((3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757 : Rat) / (43392181396484375 * 2 ^ 494)), ((3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS004G020082F03AtanValue : QI := ⟨((1575269119745 : Rat) / 1099511627776), ((1575269119747 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a756d53659bf4427 : q11EdgeS004G020082F03AtanSeries.lo = N3.frac (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbd59f1e7dcf153e : q11EdgeS004G020082F03AtanSeries.hi = N3.frac (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanSeries_exact : atser q11EdgeS004G020082F03AtanRatio = q11EdgeS004G020082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082F03AtanRatio q11EdgeS004G020082F03AtanDown q11EdgeS004G020082F03AtanUp q11EdgeS004G020082F03AtanH0 q11EdgeS004G020082F03AtanP6 q11EdgeS004G020082F03AtanSeries
    q11EdgeS004G020082F03AtanDown_exact q11EdgeS004G020082F03AtanUp_exact q11EdgeS004G020082F03AtanH0_exact q11EdgeS004G020082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F03AtanDown = N3.frac (-29491681593) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G020082F03AtanUp = N3.frac (-117966726371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082F03AtanH0 = N3.frac (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f82296cf68d3d82
  have hBridge7 : q11EdgeS004G020082F03AtanP6 = N3.frac (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b09cf7e1217a5f54
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-29491681593 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29491681592 rfl
  have hBridge11 : q11EdgeS004G020082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-29491681593 : Int) * (85863431034690482563883558033978165775563073818461795917765855519779570405200825977272202023249021766946812296912327 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (-2532256968557606249081572175066021140167076073342429970241697822916580603936508750942314836759630533299521640026875324920696911 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanH0) = N3.frac (-2532256968557606249081572175066021140167076073342429970241697822916580603936508750942314836759630533299521640026875324920696911) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082F03AtanDown) = N3.frac (29491681593) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29491681593) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29491681593 : Int) * (432906828984405170787574028494379880311806870089348016626977388874987387771106108492730096773883741961493530404764766203981601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) = N3.frac (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) / (13 : Rat)) = N3.frac (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-2532256968557606249081572175066021140167076073342429970241697822916580603936508750942314836759630533299521640026875324920696911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanH0) - (((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) / (13 : Rat))) = N3.frac (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-2532256968557606249081572175066021140167076073342429970241697822916580603936508750942314836759630533299521640026875324920696911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (12767150359843380859369918289272560620141257771184967167328887006711668522036283317084909169343455835927740465426786894952912665522370393 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-2487315050340095969926578549124913759988542632835762267674188128328168182567501740064791387647853931117031690095024276360244272638595016352033872391893 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanH0) + (((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) / (13 : Rat))) = N3.frac (-2487315050340095969926578549124913759988542632835762267674188128328168182567501740064791387647853931117031690095024276360244272638595016352033872391893) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-117966726371 : Int) * 274877906944 - (-29491681593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G020082F03AtanUp - q11EdgeS004G020082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-2487315050340095969926578549124913759988542632835762267674188128328168182567501740064791387647853931117031690095024276360244272638595016352033872391893 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanH0) + (((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F03AtanUp - q11EdgeS004G020082F03AtanDown)) = N3.frac (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082F03AtanSeries.lo = N3.frac (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a756d53659bf4427
  have hBridge53 : q11EdgeS004G020082F03AtanSeries.hi = N3.frac (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbd59f1e7dcf153e
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanH0) - (((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) / (13 : Rat))) = q11EdgeS004G020082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082F03AtanDown * q11EdgeS004G020082F03AtanH0) + (((-q11EdgeS004G020082F03AtanDown) * q11EdgeS004G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F03AtanUp - q11EdgeS004G020082F03AtanDown)) = q11EdgeS004G020082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_45668e762adf2941 : q11EdgeS004G020082F03AtanShifted.lo = N3.frac (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_167144163bb55a35 : q11EdgeS004G020082F03AtanShifted.hi = N3.frac (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanShifted_exact : atanS q11EdgeS004G020082F03AtanReduced = q11EdgeS004G020082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082F03AtanReduced q11EdgeS004G020082F03AtanRatio q11EdgeS004G020082F03AtanIndex q11EdgeS004G020082F03AtanSeries q11EdgeS004G020082F03AtanShifted
    q11EdgeS004G020082F03AtanIndex_exact q11EdgeS004G020082F03AtanRatio_exact q11EdgeS004G020082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082F03AtanSeries.lo = N3.frac (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a756d53659bf4427
  have hBridge9 : q11EdgeS004G020082F03AtanSeries.hi = N3.frac (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbd59f1e7dcf153e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-2487315050340989670451767585785069654268791712079172155718171076029881204657971556861333927480049874758885732003539218192824147721241720238620438319403 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G020082F03AtanSeries.lo) = N3.frac (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-2487315050318930426275090476472117450702843940795384231250973426412771187967361523994929240120595247720246895065894871731069801537170488752608613609173 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G020082F03AtanSeries.hi) = N3.frac (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082F03AtanShifted.lo = N3.frac (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45668e762adf2941
  have hBridge21 : q11EdgeS004G020082F03AtanShifted.hi = N3.frac (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_167144163bb55a35
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G020082F03AtanSeries.lo) = q11EdgeS004G020082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G020082F03AtanSeries.hi) = q11EdgeS004G020082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c8c14d3d23843a6 : q11EdgeS004G020082F03AtanPositive.lo = N3.frac (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82c80bc09186a2d8 : q11EdgeS004G020082F03AtanPositive.hi = N3.frac (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F03AtanPositive_exact : atanP q11EdgeS004G020082F03AtanMagnitude = q11EdgeS004G020082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082F03AtanMagnitude q11EdgeS004G020082F03AtanReduced q11EdgeS004G020082F03AtanShifted q11EdgeS004G020082F03AtanPositive
    q11EdgeS004G020082F03AtanReduced_exact q11EdgeS004G020082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F03AtanMagnitude = N3.frac (10690003613480767700263) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (1 : Int) * 1485718485850000000000 < (10690003613480767700263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9204285127630767700262 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082F03AtanShifted.lo = N3.frac (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45668e762adf2941
  have hBridge24 : q11EdgeS004G020082F03AtanShifted.hi = N3.frac (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_167144163bb55a35
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (306488984541824619143797592623889270431462131293417663323989016909141953972571019631595766740646988108973034668999241959489801514813318484287414515345409523811711803 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F03AtanShifted.hi) = N3.frac (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (306488984539720885678295747071542519143982939295359787699067406200019787895331450729911807754642769686475730366506785886087061396404163950360056595963141769020736709 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F03AtanShifted.lo) = N3.frac (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082F03AtanPositive.lo = N3.frac (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c8c14d3d23843a6
  have hBridge46 : q11EdgeS004G020082F03AtanPositive.hi = N3.frac (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82c80bc09186a2d8
  have hInt47 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F03AtanShifted.hi) = q11EdgeS004G020082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F03AtanShifted.lo) = q11EdgeS004G020082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082F03AtanValue_exact : atanI q11EdgeS004G020082F03AtanArgument = q11EdgeS004G020082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082F03AtanArgument q11EdgeS004G020082F03AtanMagnitude q11EdgeS004G020082F03AtanPositive q11EdgeS004G020082F03AtanValue
    q11EdgeS004G020082F03AtanMagnitude_exact q11EdgeS004G020082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F03AtanArgument = N3.frac (10690003613480767700263) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (0 : Int) * 1485718485850000000000 ≤ (10690003613480767700263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10690003613480767700263 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F03AtanPositive.lo = N3.frac (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c8c14d3d23843a6
  have hBridge10 : q11EdgeS004G020082F03AtanPositive.hi = N3.frac (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82c80bc09186a2d8
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1575269119745 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) ≤ (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 507022440777548827378114911968678357912838480299619640723048783408399889200948316074549564840830511779438691773396113476036302958182771620190860623410560638157586432 rfl
  have hInt13 : (3179686290436632596009555884723097932622507316658297521542758202044189531295376045567759810793833442676883553349942681626650758785207554371004977378887778741612610757 : Int) * 1099511627776 < ((1575269119745 : Int)+1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1712345669212726899619739368587400812580305511751258286840883117575262831366228804479730555305870811467000767070728907488696242251311243714749811376589439361842413567 rfl
  have hBridge14 : (rdn q11EdgeS004G020082F03AtanPositive.lo) = N3.frac (1575269119745) 1099511627776 := root129_rdn_cert (1575269119745 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1575269119747 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 600733750049158060620946316906632057300863123269078033084901331781865030227614715096717793306492752470370023354424210271754549204004713723083366735167029471908724735 rfl
  have hInt17 : (3179686290438736329486154570825396062544975780059135793020145532713566087010435273974362083382673546702152258253168644316285696197837334009755998024317516573078289211 : Int) * 1099511627776 ≤ (1575269119747 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1618634359941117666376907963649447113192280868781799894479030569201797690339562405457562326840208570776069435489700810692977996005489301611857305264832970528091275264 rfl
  have hBridge18 : (rup q11EdgeS004G020082F03AtanPositive.hi) = N3.frac (1575269119747) 1099511627776 := root129_rup_cert (1575269119747 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082F03AtanValue.lo = N3.frac (1575269119745) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082F03AtanValue.hi = N3.frac (1575269119747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575269119745 : Int) * 1099511627776 = (1575269119745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082F03AtanPositive.lo) = q11EdgeS004G020082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575269119747 : Int) * 1099511627776 = (1575269119747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082F03AtanPositive.hi) = q11EdgeS004G020082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082F03 : EV := ⟨⟨((5671517347795 : Rat) / 1099511627776), ((1417879336951 : Rat) / 274877906944)⟩, ⟨((949404128161 : Rat) / 549755813888), ((1898808256323 : Rat) / 1099511627776)⟩, ⟨((1575269119745 : Rat) / 1099511627776), ((1575269119747 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082F03AtU_exact : edge q11EdgeS004G020082F03U q11EdgeS004G020082Y = q11EdgeS004G020082F03 := by
  refine q11Edge082_exact q11EdgeS004G020082F03U q11EdgeS004G020082Y q11EdgeS004G020082F03LogArgument q11EdgeS004G020082F03AtanArgument q11EdgeS004G020082F03LogValue q11EdgeS004G020082F03AtanValue q11EdgeS004G020082F03
    q11EdgeS004G020082F03LogArgument_exact q11EdgeS004G020082F03AtanArgument_exact q11EdgeS004G020082F03LogValue_exact q11EdgeS004G020082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F03U = N3.frac (32070010840442303100789) (5757660409708729805000) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (5757660409708729805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757660409708729804999 rfl
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (32070010840442303100789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32070010840442303100789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082F03LogValue.lo = N3.frac (949404128161) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G020082F03LogValue.hi = N3.frac (1898808256323) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (949404128161 : Int) * (549755813888 : Int) = (949404128161 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) = N3.frac (949404128161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1898808256323 : Int) * (1099511627776 : Int) = (1898808256323 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) = N3.frac (1898808256323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082F03AtanValue.lo = N3.frac (1575269119745) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082F03AtanValue.hi = N3.frac (1575269119747) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((949404128161 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (399648314273 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) - (1 : Rat)) = N3.frac (399648314273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32070010840442303100789 : Int) * (399648314273 : Int) * (3165307284630138290966458531840000 : Int) = (12816725771099602407948044666261397 : Int) * 5757660409708729805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) - (1 : Rat))) = N3.frac (12816725771099602407948044666261397) (3165307284630138290966458531840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1575269119745 : Int) * (9891585264469182159270182912 : Int) = (10970655240908455022382421875 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.lo) = N3.frac (10970655240908455022382421875) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3165307284630138290966458531840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12816725771099602407948044666261397 : Int) * 9891585264469182159270182912 + (10970655240908455022382421875 : Int) * 3165307284630138290966458531840000) * (3165307284630138290966458531840000 : Int) = (16327335448190308015110419666261397 : Int) * 3165307284630138290966458531840000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.lo)) = N3.frac (16327335448190308015110419666261397) (3165307284630138290966458531840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1898808256323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (799296628547 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) - (1 : Rat)) = N3.frac (799296628547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32070010840442303100789 : Int) * (799296628547 : Int) * (6330614569260276581932917063680000 : Int) = (25633451542231274826736531635623583 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) - (1 : Rat))) = N3.frac (25633451542231274826736531635623583) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1575269119747 : Int) * (9891585264469182159270182912 : Int) = (10970655240922383633187265625 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.hi) = N3.frac (10970655240922383633187265625) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25633451542231274826736531635623583 : Int) * 9891585264469182159270182912 + (10970655240922383633187265625 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (32654670896421600351976381635623583 : Int) * 6330614569260276581932917063680000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.hi)) = N3.frac (32654670896421600351976381635623583) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3165307284630138290966458531840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5671517347795 : Int) * 3165307284630138290966458531840000 ≤ (16327335448190308015110419666261397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2796991614714231824504922488963072 rfl
  have hInt80 : (16327335448190308015110419666261397 : Int) * 1099511627776 < ((5671517347795 : Int)+1) * 3165307284630138290966458531840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368315669915906466461536042876927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.lo))) = N3.frac (5671517347795) 1099511627776 := root129_rdn_cert (5671517347795 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5671517347804 : Int)-1) * 6330614569260276581932917063680000 < (32654670896421600351976381635623583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11805002077898625522994048401407 rfl
  have hInt84 : (32654670896421600351976381635623583 : Int) * 1099511627776 ≤ (5671517347804 : Int) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6318809567182377956409923015278592 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.hi))) = N3.frac (5671517347804) 1099511627776 := root129_rup_cert (5671517347804 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082F03.g.lo = N3.frac (5671517347795) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5671517347795 : Int) * 1099511627776 = (5671517347795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.lo))) = q11EdgeS004G020082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082F03.g.hi = N3.frac (1417879336951) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5671517347804 : Int) * 274877906944 = (1417879336951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F03AtanValue.hi))) = q11EdgeS004G020082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082F03.l.lo = N3.frac (949404128161) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (949404128161 : Int) * 549755813888 = (949404128161 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.lo) = q11EdgeS004G020082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082F03.l.hi = N3.frac (1898808256323) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1898808256323 : Int) * 1099511627776 = (1898808256323 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F03LogValue.hi) = q11EdgeS004G020082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082F03.a.lo = N3.frac (1575269119745) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1575269119745 : Int) * 1099511627776 = (1575269119745 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082F03AtanValue.lo = q11EdgeS004G020082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082F03.a.hi = N3.frac (1575269119747) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1575269119747 : Int) * 1099511627776 = (1575269119747 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082F03AtanValue.hi = q11EdgeS004G020082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082F03_exact : edge (q11EdgeS004G020082X + frequencyEdge 3) q11EdgeS004G020082Y = q11EdgeS004G020082F03 := by
  rw [q11EdgeS004G020082F03U_exact]
  exact q11EdgeS004G020082F03AtU_exact

end Li2Lean.P0.Q11Data
end
