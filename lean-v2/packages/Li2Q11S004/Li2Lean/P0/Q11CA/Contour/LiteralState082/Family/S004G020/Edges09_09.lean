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
def q11EdgeS004G020082F00U : Rat := ((14797029611316113685789 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082F00LogArgument : Rat := ((238818320090933648311226793658501106620552521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082F00AtanArgument : Rat := ((4932343203772037895263 : Rat) / 1485718485850000000000)
theorem q11EdgeS004G020082F00U_exact : q11EdgeS004G020082X + frequencyEdge 0 = q11EdgeS004G020082F00U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 2 + (1 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (14797029611316113685789 : Int) * 5757660409708729805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G020082X + frequencyEdge 0) = N3.frac (14797029611316113685789) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082F00U = N3.frac (14797029611316113685789) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14797029611316113685789 : Int) * 5757660409708729805000 = (14797029611316113685789 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X + frequencyEdge 0) = q11EdgeS004G020082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082F00LogArgument_exact : q11EdgeS004G020082F00U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082F00LogArgument := by
  have hBridge1 : q11EdgeS004G020082F00U = N3.frac (14797029611316113685789) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14797029611316113685789 : Int) * (14797029611316113685789 : Int) * (33150653393527298359355878426495338025000000 : Int) = (218952085318165898459224293658501106620552521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082F00U * q11EdgeS004G020082F00U) = N3.frac (218952085318165898459224293658501106620552521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00U ^ 2) = (q11EdgeS004G020082F00U * q11EdgeS004G020082F00U) := pow_two q11EdgeS004G020082F00U
  have hBridge8 : (q11EdgeS004G020082F00U ^ 2) = N3.frac (218952085318165898459224293658501106620552521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((218952085318165898459224293658501106620552521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (238818320090933648311226793658501106620552521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082F00U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (238818320090933648311226793658501106620552521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082F00LogArgument = N3.frac (238818320090933648311226793658501106620552521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238818320090933648311226793658501106620552521 : Int) * 33150653393527298359355878426495338025000000 = (238818320090933648311226793658501106620552521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082F00U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082F00AtanArgument_exact : q11EdgeS004G020082F00U / q11EdgeS004G020082Y = q11EdgeS004G020082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G020082F00U = N3.frac (14797029611316113685789) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14797029611316113685789 : Int) * 1151532081941745961 * (1485718485850000000000 : Int) = (4932343203772037895263 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082F00U / q11EdgeS004G020082Y) = N3.frac (4932343203772037895263) (1485718485850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082F00AtanArgument = N3.frac (4932343203772037895263) (1485718485850000000000) := rfl
  have hInt10 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4932343203772037895263 : Int) * 1485718485850000000000 = (4932343203772037895263 : Int) * 1485718485850000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082F00U / q11EdgeS004G020082Y) = q11EdgeS004G020082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082F00LogK : Int := 3
def q11EdgeS004G020082F00LogDown : Rat := ((247528605195 : Rat) / 274877906944)
def q11EdgeS004G020082F00LogUp : Rat := ((990114420781 : Rat) / 1099511627776)
def q11EdgeS004G020082F00LogY : Rat := ((-27349301749 : Rat) / 522406512139)
theorem q11EdgeS004G020082F00LogK_exact : logRed q11EdgeS004G020082F00LogArgument = q11EdgeS004G020082F00LogK := by
  have hBridge1 : q11EdgeS004G020082F00LogArgument = N3.frac (238818320090933648311226793658501106620552521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14978266648811431014017278652850471805749881 : Int) * 238818320090933648311226793658501106620552521 + (-107903890655791239197654034234237991435392518 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082F00LogArgument.num = (238818320090933648311226793658501106620552521 : Int) ∧ q11EdgeS004G020082F00LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (14978266648811431014017278652850471805749881) (-107903890655791239197654034234237991435392518) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 238818320090933648311226793658501106620552521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (238818320090933648311226793658501106620552521 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 238818320090933648311226793658501106620552521 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265205227148218386874847027411962704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238818320090933648311226793658501106620552521 : Int) * 1 * (265205227148218386874847027411962704200000000 : Int) = (238818320090933648311226793658501106620552521 : Int) * 33150653393527298359355878426495338025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082F00LogArgument / pow2z (3 : Int)) = N3.frac (238818320090933648311226793658501106620552521) (265205227148218386874847027411962704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (265205227148218386874847027411962704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265205227148218386874847027411962704199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (238818320090933648311226793658501106620552521 : Int) * 3 ≤ (4 : Int) * 265205227148218386874847027411962704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344365948320072602565707728672347496938342437 rfl
  have hBridge42 : (q11EdgeS004G020082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (265205227148218386874847027411962704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265205227148218386874847027411962704199999999 rfl
  have hInt45 : (2 : Int) * 265205227148218386874847027411962704200000000 ≤ (238818320090933648311226793658501106620552521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186044505976364171183986326151577911461657563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G020082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 238818320090933648311226793658501106620552521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G020082F00LogDown_exact : rdn (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK) = q11EdgeS004G020082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogArgument = N3.frac (238818320090933648311226793658501106620552521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265205227148218386874847027411962704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238818320090933648311226793658501106620552521 : Int) * 1 * (265205227148218386874847027411962704200000000 : Int) = (238818320090933648311226793658501106620552521 : Int) * 33150653393527298359355878426495338025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK) = N3.frac (238818320090933648311226793658501106620552521) (265205227148218386874847027411962704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (265205227148218386874847027411962704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990114420780 : Int) * 265205227148218386874847027411962704200000000 ≤ (238818320090933648311226793658501106620552521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225680664752166453863590688715559465210423296 rfl
  have hInt18 : (238818320090933648311226793658501106620552521 : Int) * 1099511627776 < ((990114420780 : Int)+1) * 265205227148218386874847027411962704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39524562396051933011256338696403238989576703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK)) = N3.frac (990114420780) 1099511627776 := root129_rdn_cert (990114420780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F00LogDown = N3.frac (247528605195) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990114420780 : Int) * 274877906944 = (247528605195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK)) = q11EdgeS004G020082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F00LogUp_exact : rup (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK) = q11EdgeS004G020082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogArgument = N3.frac (238818320090933648311226793658501106620552521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265205227148218386874847027411962704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238818320090933648311226793658501106620552521 : Int) * 1 * (265205227148218386874847027411962704200000000 : Int) = (238818320090933648311226793658501106620552521 : Int) * 33150653393527298359355878426495338025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK) = N3.frac (238818320090933648311226793658501106620552521) (265205227148218386874847027411962704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (265205227148218386874847027411962704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990114420781 : Int)-1) * 265205227148218386874847027411962704200000000 < (238818320090933648311226793658501106620552521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225680664752166453863590688715559465210423295 rfl
  have hInt18 : (238818320090933648311226793658501106620552521 : Int) * 1099511627776 ≤ (990114420781 : Int) * 265205227148218386874847027411962704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39524562396051933011256338696403238989576704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK)) = N3.frac (990114420781) 1099511627776 := root129_rup_cert (990114420781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F00LogUp = N3.frac (990114420781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990114420781 : Int) * 1099511627776 = (990114420781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082F00LogArgument / pow2z q11EdgeS004G020082F00LogK)) = q11EdgeS004G020082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F00LogY_exact : logCoordinate q11EdgeS004G020082F00LogDown = q11EdgeS004G020082F00LogY := by
  have hBridge1 : q11EdgeS004G020082F00LogDown = N3.frac (247528605195) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((247528605195 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-27349301749 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082F00LogDown - (1 : Rat)) = N3.frac (-27349301749) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((247528605195 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (522406512139 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082F00LogDown + (1 : Rat)) = N3.frac (522406512139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27349301749 : Int) * 274877906944 * (522406512139 : Int) = (-27349301749 : Int) * 274877906944 * (522406512139 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082F00LogDown - (1 : Rat)) / (q11EdgeS004G020082F00LogDown + (1 : Rat))) = N3.frac (-27349301749) (522406512139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082F00LogDown = ((q11EdgeS004G020082F00LogDown - (1 : Rat)) / (q11EdgeS004G020082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082F00LogDown = N3.frac (-27349301749) (522406512139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt23 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27349301749 : Int) * 522406512139 = (-27349301749 : Int) * 522406512139 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082F00LogDown = q11EdgeS004G020082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082F00LogH0 : Rat := ((68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244 : Rat) / 68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045)
def q11EdgeS004G020082F00LogH1 : Rat := ((83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199 : Rat) / 249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645)
def q11EdgeS004G020082F00LogH2 : Rat := ((183292714989541804554045311735513137378018512479402482015098202733909984 : Rat) / 914669096799702166925772135259436846862627677310264427690317455493352245)
def q11EdgeS004G020082F00LogH3 : Rat := ((671743881930969109635027301023339006429987144349 : Rat) / 4692182308615252248868210258588722615412623821583)
def q11EdgeS004G020082F00LogH4 : Rat := ((273520551084818853458140 : Rat) / 2456177075327116389197889)
def q11EdgeS004G020082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F00LogP1 : Rat := ((747984306157854459001 : Rat) / 272908563925235154355321)
def q11EdgeS004G020082F00LogP2 : Rat := ((559480522258446951954654906838498389918001 : Rat) / 74479084263734162680447781882360676435121013041)
def q11EdgeS004G020082F00LogP3 : Rat := ((418482650250318491158321976264348362067574593512021600606377001 : Rat) / 20325979928882270376128269672431929930280615051339209504229276788741161)
def q11EdgeS004G020082F00LogP4 : Rat := ((313018454786584555244593322190380599545529381089299036849622734620892041043503836001 : Rat) / 5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681)
def q11EdgeS004G020082F00LogP5 : Rat := ((234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001 : Rat) / 1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601)
def q11EdgeS004G020082F00LogP6 : Rat := ((175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001 : Rat) / 413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921)
theorem q11EdgeS004G020082F00LogH6_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 6 0 = q11EdgeS004G020082F00LogH6 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082F00LogH5_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 5 1 = q11EdgeS004G020082F00LogH5 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (747984306157854459001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 272908563925235154355321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH6)) = q11EdgeS004G020082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 5 0 q11EdgeS004G020082F00LogH6 q11EdgeS004G020082F00LogH5 q11EdgeS004G020082F00LogH6_exact hBridge32
theorem q11EdgeS004G020082F00LogH4_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 4 2 = q11EdgeS004G020082F00LogH4 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH4 = N3.frac (273520551084818853458140) (2456177075327116389197889) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (747984306157854459001 : Int) * (1 : Int) * (272908563925235154355321 : Int) = (67998573287077678091 : Int) * 272908563925235154355321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH5) = N3.frac (67998573287077678091) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2456177075327116389197889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272908563925235154355321 + (67998573287077678091 : Int) * 9) * (2456177075327116389197889 : Int) = (273520551084818853458140 : Int) * 9 * 272908563925235154355321 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH5)) = N3.frac (273520551084818853458140) (2456177075327116389197889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2456177075327116389197889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2456177075327116389197889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273520551084818853458140 : Int) * 2456177075327116389197889 = (273520551084818853458140 : Int) * 2456177075327116389197889 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH5)) = q11EdgeS004G020082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 4 1 q11EdgeS004G020082F00LogH5 q11EdgeS004G020082F00LogH4 q11EdgeS004G020082F00LogH5_exact hBridge32
theorem q11EdgeS004G020082F00LogH3_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 3 3 = q11EdgeS004G020082F00LogH3 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH3 = N3.frac (671743881930969109635027301023339006429987144349) (4692182308615252248868210258588722615412623821583) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F00LogH4 = N3.frac (273520551084818853458140) (2456177075327116389197889) := rfl
  have hInt19 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2456177075327116389197889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (670311758373607464124030036941246087916089117369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (747984306157854459001 : Int) * (273520551084818853458140 : Int) * (670311758373607464124030036941246087916089117369 : Int) = (204589079623092215856752011727559787699718140 : Int) * 272908563925235154355321 * 2456177075327116389197889 := rfl
  have hBridge23 : ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH4) = N3.frac (204589079623092215856752011727559787699718140) (670311758373607464124030036941246087916089117369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (670311758373607464124030036941246087916089117369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4692182308615252248868210258588722615412623821583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 670311758373607464124030036941246087916089117369 + (204589079623092215856752011727559787699718140 : Int) * 7) * (4692182308615252248868210258588722615412623821583 : Int) = (671743881930969109635027301023339006429987144349 : Int) * 7 * 670311758373607464124030036941246087916089117369 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH4)) = N3.frac (671743881930969109635027301023339006429987144349) (4692182308615252248868210258588722615412623821583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4692182308615252248868210258588722615412623821583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4692182308615252248868210258588722615412623821583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (671743881930969109635027301023339006429987144349 : Int) * 4692182308615252248868210258588722615412623821583 = (671743881930969109635027301023339006429987144349 : Int) * 4692182308615252248868210258588722615412623821583 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH4)) = q11EdgeS004G020082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 3 2 q11EdgeS004G020082F00LogH4 q11EdgeS004G020082F00LogH3 q11EdgeS004G020082F00LogH4_exact hBridge32
theorem q11EdgeS004G020082F00LogH2_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 2 4 = q11EdgeS004G020082F00LogH2 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH2 = N3.frac (183292714989541804554045311735513137378018512479402482015098202733909984) (914669096799702166925772135259436846862627677310264427690317455493352245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F00LogH3 = N3.frac (671743881930969109635027301023339006429987144349) (4692182308615252248868210258588722615412623821583) := rfl
  have hInt19 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4692182308615252248868210258588722615412623821583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182933819359940433385154427051887369372525535462052885538063491098670449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (747984306157854459001 : Int) * (671743881930969109635027301023339006429987144349 : Int) * (182933819359940433385154427051887369372525535462052885538063491098670449 : Int) = (71779125920274233778176936725153601098595403469919295406942327047907 : Int) * 272908563925235154355321 * 4692182308615252248868210258588722615412623821583 := rfl
  have hBridge23 : ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH3) = N3.frac (71779125920274233778176936725153601098595403469919295406942327047907) (182933819359940433385154427051887369372525535462052885538063491098670449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182933819359940433385154427051887369372525535462052885538063491098670449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (914669096799702166925772135259436846862627677310264427690317455493352245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182933819359940433385154427051887369372525535462052885538063491098670449 + (71779125920274233778176936725153601098595403469919295406942327047907 : Int) * 5) * (914669096799702166925772135259436846862627677310264427690317455493352245 : Int) = (183292714989541804554045311735513137378018512479402482015098202733909984 : Int) * 5 * 182933819359940433385154427051887369372525535462052885538063491098670449 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH3)) = N3.frac (183292714989541804554045311735513137378018512479402482015098202733909984) (914669096799702166925772135259436846862627677310264427690317455493352245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (914669096799702166925772135259436846862627677310264427690317455493352245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (914669096799702166925772135259436846862627677310264427690317455493352245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183292714989541804554045311735513137378018512479402482015098202733909984 : Int) * 914669096799702166925772135259436846862627677310264427690317455493352245 = (183292714989541804554045311735513137378018512479402482015098202733909984 : Int) * 914669096799702166925772135259436846862627677310264427690317455493352245 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH3)) = q11EdgeS004G020082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 2 3 q11EdgeS004G020082F00LogH3 q11EdgeS004G020082F00LogH2 q11EdgeS004G020082F00LogH3_exact hBridge32
theorem q11EdgeS004G020082F00LogH1_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 1 5 = q11EdgeS004G020082F00LogH1 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH1 = N3.frac (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199) (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F00LogH2 = N3.frac (183292714989541804554045311735513137378018512479402482015098202733909984) (914669096799702166925772135259436846862627677310264427690317455493352245) := rfl
  have hInt19 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (914669096799702166925772135259436846862627677310264427690317455493352245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (747984306157854459001 : Int) * (183292714989541804554045311735513137378018512479402482015098202733909984 : Int) * (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) = (137100074245241796300843826921793550365629659411993508721539556648000921155159883681752565984 : Int) * 272908563925235154355321 * 914669096799702166925772135259436846862627677310264427690317455493352245 := rfl
  have hBridge23 : ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH2) = N3.frac (137100074245241796300843826921793550365629659411993508721539556648000921155159883681752565984) (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 + (137100074245241796300843826921793550365629659411993508721539556648000921155159883681752565984 : Int) * 3) * (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) = (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199 : Int) * 3 * 249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH2)) = N3.frac (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199) (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199 : Int) * 249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 = (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199 : Int) * 249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH2)) = q11EdgeS004G020082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 1 4 q11EdgeS004G020082F00LogH2 q11EdgeS004G020082F00LogH1 q11EdgeS004G020082F00LogH2_exact hBridge32
theorem q11EdgeS004G020082F00LogH0_exact : hsum (q11EdgeS004G020082F00LogY ^ 2) 0 6 = q11EdgeS004G020082F00LogH0 := by
  have hBridge1 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt2 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge6 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge8 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F00LogH0 = N3.frac (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244) (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F00LogH1 = N3.frac (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199) (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645) := rfl
  have hInt19 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (747984306157854459001 : Int) * (83344109965711448518038537431175794835844609543248015454015702308928140650956871211073133581199 : Int) * (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) = (62340086265046601005577017267600086180155157558185764267600707196506748969611281763387550214986009844999973849922199 : Int) * 272908563925235154355321 * 249621029674398620165213080812762003856436939651508065835882488256840419189405133982174143045645 := rfl
  have hBridge23 : ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH1) = N3.frac (62340086265046601005577017267600086180155157558185764267600707196506748969611281763387550214986009844999973849922199) (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 + (62340086265046601005577017267600086180155157558185764267600707196506748969611281763387550214986009844999973849922199 : Int) * 1) * (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) = (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244 : Int) * 1 * 68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH1)) = N3.frac (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244) (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244 : Int) * 68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 = (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244 : Int) * 68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F00LogY ^ 2) * q11EdgeS004G020082F00LogH1)) = q11EdgeS004G020082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 0 5 q11EdgeS004G020082F00LogH1 q11EdgeS004G020082F00LogH0 q11EdgeS004G020082F00LogH1_exact hBridge32
theorem q11EdgeS004G020082F00LogP0_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F00LogP0 := by
  have hBridge1 : q11EdgeS004G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082F00LogP1_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F00LogP1 := by
  have hBridge1 : q11EdgeS004G020082F00LogP1 = N3.frac (747984306157854459001) (272908563925235154355321) := rfl
  have hBridge2 : q11EdgeS004G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt4 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge8 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge10 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (747984306157854459001 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 1 * 272908563925235154355321 := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogP0 * (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (747984306157854459001 : Int) * 272908563925235154355321 = (747984306157854459001 : Int) * 272908563925235154355321 := rfl
  have hBridge19 : (q11EdgeS004G020082F00LogP0 * (q11EdgeS004G020082F00LogY ^ 2)) = q11EdgeS004G020082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 0 q11EdgeS004G020082F00LogP0 q11EdgeS004G020082F00LogP1 q11EdgeS004G020082F00LogP0_exact hBridge19
theorem q11EdgeS004G020082F00LogP2_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F00LogP2 := by
  have hBridge1 : q11EdgeS004G020082F00LogP2 = N3.frac (559480522258446951954654906838498389918001) (74479084263734162680447781882360676435121013041) := rfl
  have hBridge2 : q11EdgeS004G020082F00LogP1 = N3.frac (747984306157854459001) (272908563925235154355321) := rfl
  have hBridge3 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt4 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge8 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge10 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge9.trans hBridge8
  have hInt11 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74479084263734162680447781882360676435121013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747984306157854459001 : Int) * (747984306157854459001 : Int) * (74479084263734162680447781882360676435121013041 : Int) = (559480522258446951954654906838498389918001 : Int) * 272908563925235154355321 * 272908563925235154355321 := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogP1 * (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (559480522258446951954654906838498389918001) (74479084263734162680447781882360676435121013041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74479084263734162680447781882360676435121013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74479084263734162680447781882360676435121013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559480522258446951954654906838498389918001 : Int) * 74479084263734162680447781882360676435121013041 = (559480522258446951954654906838498389918001 : Int) * 74479084263734162680447781882360676435121013041 := rfl
  have hBridge19 : (q11EdgeS004G020082F00LogP1 * (q11EdgeS004G020082F00LogY ^ 2)) = q11EdgeS004G020082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 1 q11EdgeS004G020082F00LogP1 q11EdgeS004G020082F00LogP2 q11EdgeS004G020082F00LogP1_exact hBridge19
theorem q11EdgeS004G020082F00LogP3_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F00LogP3 := by
  have hBridge1 : q11EdgeS004G020082F00LogP3 = N3.frac (418482650250318491158321976264348362067574593512021600606377001) (20325979928882270376128269672431929930280615051339209504229276788741161) := rfl
  have hBridge2 : q11EdgeS004G020082F00LogP2 = N3.frac (559480522258446951954654906838498389918001) (74479084263734162680447781882360676435121013041) := rfl
  have hBridge3 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt4 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge8 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge10 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge9.trans hBridge8
  have hInt11 : (74479084263734162680447781882360676435121013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20325979928882270376128269672431929930280615051339209504229276788741161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559480522258446951954654906838498389918001 : Int) * (747984306157854459001 : Int) * (20325979928882270376128269672431929930280615051339209504229276788741161 : Int) = (418482650250318491158321976264348362067574593512021600606377001 : Int) * 74479084263734162680447781882360676435121013041 * 272908563925235154355321 := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogP2 * (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (418482650250318491158321976264348362067574593512021600606377001) (20325979928882270376128269672431929930280615051339209504229276788741161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20325979928882270376128269672431929930280615051339209504229276788741161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20325979928882270376128269672431929930280615051339209504229276788741161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418482650250318491158321976264348362067574593512021600606377001 : Int) * 20325979928882270376128269672431929930280615051339209504229276788741161 = (418482650250318491158321976264348362067574593512021600606377001 : Int) * 20325979928882270376128269672431929930280615051339209504229276788741161 := rfl
  have hBridge19 : (q11EdgeS004G020082F00LogP2 * (q11EdgeS004G020082F00LogY ^ 2)) = q11EdgeS004G020082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 2 q11EdgeS004G020082F00LogP2 q11EdgeS004G020082F00LogP3 q11EdgeS004G020082F00LogP2_exact hBridge19
theorem q11EdgeS004G020082F00LogP4_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F00LogP4 := by
  have hBridge1 : q11EdgeS004G020082F00LogP4 = N3.frac (313018454786584555244593322190380599545529381089299036849622734620892041043503836001) (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681) := rfl
  have hBridge2 : q11EdgeS004G020082F00LogP3 = N3.frac (418482650250318491158321976264348362067574593512021600606377001) (20325979928882270376128269672431929930280615051339209504229276788741161) := rfl
  have hBridge3 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt4 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge8 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge10 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge9.trans hBridge8
  have hInt11 : (20325979928882270376128269672431929930280615051339209504229276788741161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418482650250318491158321976264348362067574593512021600606377001 : Int) * (747984306157854459001 : Int) * (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 : Int) = (313018454786584555244593322190380599545529381089299036849622734620892041043503836001 : Int) * 20325979928882270376128269672431929930280615051339209504229276788741161 * 272908563925235154355321 := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogP3 * (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (313018454786584555244593322190380599545529381089299036849622734620892041043503836001) (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313018454786584555244593322190380599545529381089299036849622734620892041043503836001 : Int) * 5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 = (313018454786584555244593322190380599545529381089299036849622734620892041043503836001 : Int) * 5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 := rfl
  have hBridge19 : (q11EdgeS004G020082F00LogP3 * (q11EdgeS004G020082F00LogY ^ 2)) = q11EdgeS004G020082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 3 q11EdgeS004G020082F00LogP3 q11EdgeS004G020082F00LogP4 q11EdgeS004G020082F00LogP3_exact hBridge19
theorem q11EdgeS004G020082F00LogP5_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F00LogP5 := by
  have hBridge1 : q11EdgeS004G020082F00LogP5 = N3.frac (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001) (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601) := rfl
  have hBridge2 : q11EdgeS004G020082F00LogP4 = N3.frac (313018454786584555244593322190380599545529381089299036849622734620892041043503836001) (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681) := rfl
  have hBridge3 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt4 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge8 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge10 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge9.trans hBridge8
  have hInt11 : (5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313018454786584555244593322190380599545529381089299036849622734620892041043503836001 : Int) * (747984306157854459001 : Int) * (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 : Int) = (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001 : Int) * 5547133992764413781449179573616933419031931992255734796352944183485342648653447421826092067681 * 272908563925235154355321 := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogP4 * (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001) (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001 : Int) * 1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 = (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001 : Int) * 1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 := rfl
  have hBridge19 : (q11EdgeS004G020082F00LogP4 * (q11EdgeS004G020082F00LogY ^ 2)) = q11EdgeS004G020082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 4 q11EdgeS004G020082F00LogP4 q11EdgeS004G020082F00LogP5 q11EdgeS004G020082F00LogP4_exact hBridge19
theorem q11EdgeS004G020082F00LogP6_exact : (q11EdgeS004G020082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F00LogP6 := by
  have hBridge1 : q11EdgeS004G020082F00LogP6 = N3.frac (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001) (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921) := rfl
  have hBridge2 : q11EdgeS004G020082F00LogP5 = N3.frac (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001) (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601) := rfl
  have hBridge3 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hInt4 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge8 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge10 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge9.trans hBridge8
  have hInt11 : (1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234132891718147185502611080231483708731546527384234431024435147049437666585379838550494785843406082295001 : Int) * (747984306157854459001 : Int) * (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 : Int) = (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001 : Int) * 1513860371866191938657722123206648287062103075363138238937886337041268087342015963376449375322879299232677317454480601 * 272908563925235154355321 := rfl
  have hBridge15 : (q11EdgeS004G020082F00LogP5 * (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001) (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001 : Int) * 413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 = (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001 : Int) * 413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 := rfl
  have hBridge19 : (q11EdgeS004G020082F00LogP5 * (q11EdgeS004G020082F00LogY ^ 2)) = q11EdgeS004G020082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00LogY ^ 2) 5 q11EdgeS004G020082F00LogP5 q11EdgeS004G020082F00LogP6 q11EdgeS004G020082F00LogP5_exact hBridge19
def q11EdgeS004G020082F00LogPositive : QI := ⟨((2171140376491 : Rat) / 1099511627776), ((2171140376493 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082F00LogPositive_exact : logPos q11EdgeS004G020082F00LogArgument q11EdgeS004G020082F00LogK = q11EdgeS004G020082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082F00LogArgument q11EdgeS004G020082F00LogK q11EdgeS004G020082F00LogDown q11EdgeS004G020082F00LogUp q11EdgeS004G020082F00LogY q11EdgeS004G020082F00LogH0 q11EdgeS004G020082F00LogP6 q11EdgeS004G020082F00LogPositive
    q11EdgeS004G020082F00LogDown_exact q11EdgeS004G020082F00LogUp_exact q11EdgeS004G020082F00LogY_exact q11EdgeS004G020082F00LogH0_exact q11EdgeS004G020082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F00LogDown = N3.frac (247528605195) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G020082F00LogUp = N3.frac (990114420781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082F00LogY = N3.frac (-27349301749) (522406512139) := rfl
  have hBridge7 : q11EdgeS004G020082F00LogH0 = N3.frac (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244) (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045) := rfl
  have hBridge8 : q11EdgeS004G020082F00LogP6 = N3.frac (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001) (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (247528605195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247528605194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (522406512139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522406512138 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27349301749 : Int) * 1 < (0 : Int) * 522406512139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27349301748 rfl
  have hBridge16 : q11EdgeS004G020082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082F00LogY) = N3.frac (27349301749) (522406512139) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27349301749) (522406512139))
  have hInt18 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27349301749 : Int) * (68186056820243683840603072561566773003974793548899406516472485874053570679360329633703609439744554475315479259301549244 : Int) * (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) = (-1864841043051303961068008649622832055097893805158828455666022955225631114300724581452266654998018653824971414233189085257338827756 : Int) * 522406512139 * 68123716733978637239597495544299172917794638391341220752204885166857063930390718351940221889529568465470479285451627045 := rfl
  have hBridge22 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0) = N3.frac (-1864841043051303961068008649622832055097893805158828455666022955225631114300724581452266654998018653824971414233189085257338827756) (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1864841043051303961068008649622832055097893805158828455666022955225631114300724581452266654998018653824971414233189085257338827756 : Int) * (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) = (-3729682086102607922136017299245664110195787610317656911332045910451262228601449162904533309996037307649942828466378170514677655512 : Int) * 1 * 35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) = N3.frac (-3729682086102607922136017299245664110195787610317656911332045910451262228601449162904533309996037307649942828466378170514677655512) (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215829878800878520816238711163912272593280608823298443096124402680997923730159878620071310111089931281892379944391327557154362271761086638817436153833019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27349301749 : Int) * (175127728560530391110531647376462123568721036281569923253415550273700841080223592544690837736179801581787430878136267341754001 : Int) * (215829878800878520816238711163912272593280608823298443096124402680997923730159878620071310111089931281892379944391327557154362271761086638817436153833019 : Int) = (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * 522406512139 * 413145460069324905097282840447038603858640726298885382463569547767355849098790360399143435669134602448988365987256193860243746971491055627921 := rfl
  have hBridge32 : ((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) = N3.frac (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749) (215829878800878520816238711163912272593280608823298443096124402680997923730159878620071310111089931281892379944391327557154362271761086638817436153833019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (522406512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27349301749 : Int) * (-27349301749 : Int) * (272908563925235154355321 : Int) = (747984306157854459001 : Int) * 522406512139 * 522406512139 := rfl
  have hBridge37 : (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) = N3.frac (747984306157854459001) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082F00LogY ^ 2) = (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogY) := pow_two q11EdgeS004G020082F00LogY
  have hBridge39 : (q11EdgeS004G020082F00LogY ^ 2) = N3.frac (747984306157854459001) (272908563925235154355321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 272908563925235154355321 - (747984306157854459001 : Int) * 1) * (272908563925235154355321 : Int) = (272160579619077299896320 : Int) * 1 * 272908563925235154355321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2)) = N3.frac (272160579619077299896320) (272908563925235154355321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (215829878800878520816238711163912272593280608823298443096124402680997923730159878620071310111089931281892379944391327557154362271761086638817436153833019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (272908563925235154355321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (215238335025846105122718099542310685179466667822791661482279873768955564390229855561935862277340633294956888351104196469947497640085608386535725968916480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (272160579619077299896320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * 272908563925235154355321 * (215238335025846105122718099542310685179466667822791661482279873768955564390229855561935862277340633294956888351104196469947497640085608386535725968916480 : Int) = (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * 215829878800878520816238711163912272593280608823298443096124402680997923730159878620071310111089931281892379944391327557154362271761086638817436153833019 * (272160579619077299896320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))) = N3.frac (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749) (215238335025846105122718099542310685179466667822791661482279873768955564390229855561935862277340633294956888351104196469947497640085608386535725968916480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (215238335025846105122718099542310685179466667822791661482279873768955564390229855561935862277340633294956888351104196469947497640085608386535725968916480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) = (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * 1 * 215238335025846105122718099542310685179466667822791661482279873768955564390229855561935862277340633294956888351104196469947497640085608386535725968916480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2)))) = N3.frac (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749) (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G020082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G020082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990114420781 : Int) * 274877906944 - (247528605195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G020082F00LogUp - q11EdgeS004G020082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990114420780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (247528605195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (990114420780 : Int) = (1 : Int) * 1099511627776 * (247528605195 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082F00LogUp - q11EdgeS004G020082F00LogDown) / q11EdgeS004G020082F00LogDown) = N3.frac (1) (990114420780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21523833502584610512271809954231068517946666782279166148227987376895556439022985556193586227734063329495688835110419646994749764008560838653572596891648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3729682086102607922136017299245664110195787610317656911332045910451262228601449162904533309996037307649942828466378170514677655512 : Int) * 107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 - (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * 35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255) * (21523833502584610512271809954231068517946666782279166148227987376895556439022985556193586227734063329495688835110419646994749764008560838653572596891648 : Int) = (-2255716529663501270890000785169268127769315760021363708133692297724430359127410190407310916892937315288803039255742858660207449766388067530050051579585 : Int) * 35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 * 107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) = N3.frac (-2255716529663501270890000785169268127769315760021363708133692297724430359127410190407310916892937315288803039255742858660207449766388067530050051579585) (21523833502584610512271809954231068517946666782279166148227987376895556439022985556193586227734063329495688835110419646994749764008560838653572596891648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21523833502584610512271809954231068517946666782279166148227987376895556439022985556193586227734063329495688835110419646994749764008560838653572596891648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2255716529663501270890000785169268127769315760021363708133692297724430359127410190407310916892937315288803039255742858660207449766388067530050051579585 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21523833502584610512271809954231068517946666782279166148227987376895556439022985556193586227734063329495688835110419646994749764008560838653572596891648) * (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 : Int) = (20266455169587680828277050214859830383453763704479499866378160680968591392343674007122504037829872364126920380049936468202199954609767660298447829681784579551133229899 : Int) * 21523833502584610512271809954231068517946666782279166148227987376895556439022985556193586227734063329495688835110419646994749764008560838653572596891648 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogK : Rat) * L2.lo)) = N3.frac (20266455169587680828277050214859830383453763704479499866378160680968591392343674007122504037829872364126920380049936468202199954609767660298447829681784579551133229899) (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35873055837641017520453016590385114196577777970465276913713312294825927398371642593655977046223438882492814725184032744991249606680934731089287661486080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3729682086102607922136017299245664110195787610317656911332045910451262228601449162904533309996037307649942828466378170514677655512 : Int) * 107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 + (4789621093018911077966917235912926817550276359268632758500433679324323841658130148893576489162377447979251949861628822270164280277047749 : Int) * 35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255) * (35873055837641017520453016590385114196577777970465276913713312294825927398371642593655977046223438882492814725184032744991249606680934731089287661486080 : Int) = (-3759527549439165591735939296008061568337368991417727813371914317118878264923230767796290422734796263097012290507939444932379175191431932440563234600809 : Int) * 35588273252943008388874466507536924289127544809895312871377800053934815808629557857735789600734882025556235539181433449981093199255 * 107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) = N3.frac (-3759527549439165591735939296008061568337368991417727813371914317118878264923230767796290422734796263097012290507939444932379175191431932440563234600809) (35873055837641017520453016590385114196577777970465276913713312294825927398371642593655977046223438882492814725184032744991249606680934731089287661486080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35873055837641017520453016590385114196577777970465276913713312294825927398371642593655977046223438882492814725184032744991249606680934731089287661486080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990114420780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3759527549439165591735939296008061568337368991417727813371914317118878264923230767796290422734796263097012290507939444932379175191431932440563234600809 : Int) * 990114420780 + (1 : Int) * 35873055837641017520453016590385114196577777970465276913713312294825927398371642593655977046223438882492814725184032744991249606680934731089287661486080) * (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) = (-11278582648208803107835372194312490849794813870371063722191280796002853101833104164712357315793426985242046140241199833215159084132113221599642957801019 : Int) * 35873055837641017520453016590385114196577777970465276913713312294825927398371642593655977046223438882492814725184032744991249606680934731089287661486080 * 990114420780 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogUp - q11EdgeS004G020082F00LogDown) / q11EdgeS004G020082F00LogDown)) = N3.frac (-11278582648208803107835372194312490849794813870371063722191280796002853101833104164712357315793426985242046140241199833215159084132113221599642957801019) (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11278582648208803107835372194312490849794813870371063722191280796002853101833104164712357315793426985242046140241199833215159084132113221599642957801019 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240) * (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 : Int) = (20266455169598047577748475198272822760423658311932771812927231105463667208119294143190622191903263742009388875366778109630986565902271342507036291229353321595563351221 : Int) * 107619167512923052561359049771155342589733333911395830741139936884477782195114927780967931138670316647478444175552098234973748820042804193267862984458240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogUp - q11EdgeS004G020082F00LogDown) / q11EdgeS004G020082F00LogDown)) + ((q11EdgeS004G020082F00LogK : Rat) * L2.hi)) = N3.frac (20266455169598047577748475198272822760423658311932771812927231105463667208119294143190622191903263742009388875366778109630986565902271342507036291229353321595563351221) (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2171140376491 : Int) * 10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 ≤ (20266455169587680828277050214859830383453763704479499866378160680968591392343674007122504037829872364126920380049936468202199954609767660298447829681784579551133229899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2542333330904788985443322880054991467377952508757381412369237525521360647462150394420640534247319011980051883326590378866360391067665680122980374842261031693922074624 rfl
  have hInt115 : (20266455169587680828277050214859830383453763704479499866378160680968591392343674007122504037829872364126920380049936468202199954609767660298447829681784579551133229899 : Int) * 1099511627776 < ((2171140376491 : Int)+1) * 10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7721030270104871025977790112341872716976193867985537626512058335196201283682080236546302361515154728357171567863604536425783318119155703664924649157738968306077925375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogK : Rat) * L2.lo))) = N3.frac (2171140376491) 1099511627776 := root129_rdn_cert (2171140376491 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2171140376493 : Int)-1) * 10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 < (20266455169598047577748475198272822760423658311932771812927231105463667208119294143190622191903263742009388875366778109630986565902271342507036291229353321595563351221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3677331315967600084715258356906361671135385939378950669728054764786994500417119765784616502761304570500814466721280830349923573519754419793966971370273840731307114495 rfl
  have hInt119 : (20266455169598047577748475198272822760423658311932771812927231105463667208119294143190622191903263742009388875366778109630986565902271342507036291229353321595563351221 : Int) * 1099511627776 ≤ (2171140376493 : Int) * 10263363601009660011421112992396864184354146376742919038881295860717561931144230630966942895762473740337223451190194915292143709186821383787905024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6586032285042059926705854635490502513218760437363968369153241095930567430727110865182326393001169169836408984468914084942220135667066963993938052629726159268692885504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogUp - q11EdgeS004G020082F00LogDown) / q11EdgeS004G020082F00LogDown)) + ((q11EdgeS004G020082F00LogK : Rat) * L2.hi))) = N3.frac (2171140376493) 1099511627776 := root129_rup_cert (2171140376493 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082F00LogPositive.lo = N3.frac (2171140376491) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G020082F00LogPositive.hi = N3.frac (2171140376493) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2171140376491 : Int) * 1099511627776 = (2171140376491 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogK : Rat) * L2.lo))) = q11EdgeS004G020082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2171140376493 : Int) * 1099511627776 = (2171140376493 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082F00LogY * q11EdgeS004G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F00LogY) * q11EdgeS004G020082F00LogP6) / ((1 : Rat) - (q11EdgeS004G020082F00LogY ^ 2))))) + ((q11EdgeS004G020082F00LogUp - q11EdgeS004G020082F00LogDown) / q11EdgeS004G020082F00LogDown)) + ((q11EdgeS004G020082F00LogK : Rat) * L2.hi))) = q11EdgeS004G020082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082F00LogValue : QI := ⟨((2171140376491 : Rat) / 1099511627776), ((2171140376493 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082F00LogValue_exact : logI q11EdgeS004G020082F00LogArgument = q11EdgeS004G020082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082F00LogArgument q11EdgeS004G020082F00LogK q11EdgeS004G020082F00LogPositive q11EdgeS004G020082F00LogValue q11EdgeS004G020082F00LogK_exact q11EdgeS004G020082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F00LogArgument = N3.frac (238818320090933648311226793658501106620552521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (238818320090933648311226793658501106620552521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238818320090933648311226793658501106620552520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F00LogPositive.lo = N3.frac (2171140376491) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082F00LogPositive.hi = N3.frac (2171140376493) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082F00LogValue.lo = N3.frac (2171140376491) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082F00LogValue.hi = N3.frac (2171140376493) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2171140376491 : Int) * 1099511627776 = (2171140376491 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082F00LogPositive.lo = q11EdgeS004G020082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2171140376493 : Int) * 1099511627776 = (2171140376493 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082F00LogPositive.hi = q11EdgeS004G020082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082F00AtanMagnitude : Rat := ((4932343203772037895263 : Rat) / 1485718485850000000000)
def q11EdgeS004G020082F00AtanReduced : Rat := ((1485718485850000000000 : Rat) / 4932343203772037895263)
def q11EdgeS004G020082F00AtanRatio : Rat := ((1010530739627962104737 : Rat) / 21215091300938151581052)
def q11EdgeS004G020082F00AtanDown : Rat := ((52372638075 : Rat) / 1099511627776)
def q11EdgeS004G020082F00AtanUp : Rat := ((13093159519 : Rat) / 274877906944)
def q11EdgeS004G020082F00AtanIndex : Nat := 1
theorem q11EdgeS004G020082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082F00AtanArgument = q11EdgeS004G020082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082F00AtanArgument = N3.frac (4932343203772037895263) (1485718485850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (0 : Int) * 1485718485850000000000 ≤ (4932343203772037895263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932343203772037895263 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082F00AtanMagnitude = N3.frac (4932343203772037895263) (1485718485850000000000) := rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4932343203772037895263 : Int) * 1485718485850000000000 = (4932343203772037895263 : Int) * 1485718485850000000000 := rfl
  have hBridge11 : q11EdgeS004G020082F00AtanArgument = q11EdgeS004G020082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082F00AtanMagnitude = q11EdgeS004G020082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G020082F00AtanMagnitude = N3.frac (4932343203772037895263) (1485718485850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt5 : (1 : Int) * 1485718485850000000000 < (4932343203772037895263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3446624717922037895262 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1485718485850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1485718485850000000000 * (4932343203772037895263 : Int) = (1485718485850000000000 : Int) * 1 * (4932343203772037895263 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082F00AtanMagnitude) = N3.frac (1485718485850000000000) (4932343203772037895263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082F00AtanReduced = N3.frac (1485718485850000000000) (4932343203772037895263) := rfl
  have hInt14 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1485718485850000000000 : Int) * 4932343203772037895263 = (1485718485850000000000 : Int) * 4932343203772037895263 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082F00AtanMagnitude) = q11EdgeS004G020082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082F00AtanIndex_exact : atIdx q11EdgeS004G020082F00AtanReduced = q11EdgeS004G020082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G020082F00AtanReduced = N3.frac (1485718485850000000000) (4932343203772037895263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4932343203772037895263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4932343203772037895262 rfl
  have hInt12 : (1 : Int) * 4932343203772037895263 ≤ (1485718485850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6953404683027962104737 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4932343203772037895263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4932343203772037895262 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1485718485850000000000 : Int) * 8 < (3 : Int) * 4932343203772037895263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2911281724516113685788 rfl
  have hBridge25 : q11EdgeS004G020082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G020082F00AtanIndex]
theorem q11EdgeS004G020082F00AtanRatio_exact : (q11EdgeS004G020082F00AtanReduced - (q11EdgeS004G020082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082F00AtanReduced * ((q11EdgeS004G020082F00AtanIndex : Rat) / 4)) = q11EdgeS004G020082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G020082F00AtanReduced = N3.frac (1485718485850000000000) (4932343203772037895263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G020082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G020082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19729372815088151581052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1485718485850000000000 : Int) * 4 - (1 : Int) * 4932343203772037895263) * (19729372815088151581052 : Int) = (1010530739627962104737 : Int) * 4932343203772037895263 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082F00AtanReduced - ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1010530739627962104737) (19729372815088151581052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485718485850000000000 : Int) * (1 : Int) * (4932343203772037895263 : Int) = (371429621462500000000 : Int) * 4932343203772037895263 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082F00AtanReduced * ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (371429621462500000000) (4932343203772037895263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4932343203772037895263 + (371429621462500000000 : Int) * 1) * (4932343203772037895263 : Int) = (5303772825234537895263 : Int) * 1 * 4932343203772037895263 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082F00AtanReduced * ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5303772825234537895263) (4932343203772037895263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19729372815088151581052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4932343203772037895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21215091300938151581052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5303772825234537895263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1010530739627962104737 : Int) * 4932343203772037895263 * (21215091300938151581052 : Int) = (1010530739627962104737 : Int) * 19729372815088151581052 * (5303772825234537895263 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F00AtanReduced - ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F00AtanReduced * ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1010530739627962104737) (21215091300938151581052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082F00AtanRatio = N3.frac (1010530739627962104737) (21215091300938151581052) := rfl
  have hInt35 : (21215091300938151581052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21215091300938151581052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1010530739627962104737 : Int) * 21215091300938151581052 = (1010530739627962104737 : Int) * 21215091300938151581052 := rfl
  have hBridge38 : ((q11EdgeS004G020082F00AtanReduced - ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F00AtanReduced * ((q11EdgeS004G020082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082F00AtanDown_exact : rdn q11EdgeS004G020082F00AtanRatio = q11EdgeS004G020082F00AtanDown := by
  have hBridge1 : q11EdgeS004G020082F00AtanRatio = N3.frac (1010530739627962104737) (21215091300938151581052) := rfl
  have hInt2 : 0 < (21215091300938151581052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52372638075 : Int) * 21215091300938151581052 ≤ (1010530739627962104737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13911121711096446620012 rfl
  have hInt4 : (1010530739627962104737 : Int) * 1099511627776 < ((52372638075 : Int)+1) * 21215091300938151581052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7303969589841704961039 rfl
  have hBridge5 : (rdn q11EdgeS004G020082F00AtanRatio) = N3.frac (52372638075) 1099511627776 := root129_rdn_cert (52372638075 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52372638075 : Int) * 1099511627776 = (52372638075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082F00AtanRatio) = q11EdgeS004G020082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082F00AtanUp_exact : rup q11EdgeS004G020082F00AtanRatio = q11EdgeS004G020082F00AtanUp := by
  have hBridge1 : q11EdgeS004G020082F00AtanRatio = N3.frac (1010530739627962104737) (21215091300938151581052) := rfl
  have hInt2 : 0 < (21215091300938151581052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52372638076 : Int)-1) * 21215091300938151581052 < (1010530739627962104737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13911121711096446620011 rfl
  have hInt4 : (1010530739627962104737 : Int) * 1099511627776 ≤ (52372638076 : Int) * 21215091300938151581052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7303969589841704961040 rfl
  have hBridge5 : (rup q11EdgeS004G020082F00AtanRatio) = N3.frac (52372638076) 1099511627776 := root129_rup_cert (52372638076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F00AtanUp = N3.frac (13093159519) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52372638076 : Int) * 274877906944 = (13093159519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082F00AtanRatio) = q11EdgeS004G020082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082F00AtanH0 : Rat := ((198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G020082F00AtanH1 : Rat := ((164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G020082F00AtanH2 : Rat := ((135827131481600422273322716489728503975060487884718188744121509215891975877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G020082F00AtanH3 : Rat := ((16048200842512754627667923198877020277550318137111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G020082F00AtanH4 : Rat := ((13273497976790506464417311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F00AtanP1 : Rat := ((2742893218934939705625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082F00AtanP2 : Rat := ((7523463210479275080469570155654161656640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082F00AtanP3 : Rat := ((20636056222930094627062399094216622469572802304346998263916015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082F00AtanP4 : Rat := ((56602498679435120970994905783915230362310806449532309762685517594112556958160400390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082F00AtanP5 : Rat := ((155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082F00AtanP6 : Rat := ((425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082F00AtanH6_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 6 0 = q11EdgeS004G020082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082F00AtanH5_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 5 1 = q11EdgeS004G020082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2742893218934939705625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH6)) = q11EdgeS004G020082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F00AtanDown ^ 2) 5 0 q11EdgeS004G020082F00AtanH6 q11EdgeS004G020082F00AtanH5 q11EdgeS004G020082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d018b58dd455061e : q11EdgeS004G020082F00AtanH4 = N3.frac (13273497976790506464417311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanH4_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 4 2 = q11EdgeS004G020082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH4 = N3.frac (13273497976790506464417311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d018b58dd455061e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2742893218934939705625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2742893218934939705625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH5) = N3.frac (-2742893218934939705625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2742893218934939705625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273497976790506464417311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH5)) = N3.frac (13273497976790506464417311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273497976790506464417311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273497976790506464417311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH5)) = q11EdgeS004G020082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F00AtanDown ^ 2) 4 1 q11EdgeS004G020082F00AtanH5 q11EdgeS004G020082F00AtanH4 q11EdgeS004G020082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05a0ef6317fad3b3 : q11EdgeS004G020082F00AtanH3 = N3.frac (16048200842512754627667923198877020277550318137111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanH3_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 3 3 = q11EdgeS004G020082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH3 = N3.frac (16048200842512754627667923198877020277550318137111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_05a0ef6317fad3b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F00AtanH4 = N3.frac (13273497976790506464417311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d018b58dd455061e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2742893218934939705625 : Int) * (13273497976790506464417311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4045309732453924653229994428870419809277119375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH4) = N3.frac (-4045309732453924653229994428870419809277119375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4045309732453924653229994428870419809277119375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16048200842512754627667923198877020277550318137111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH4)) = N3.frac (16048200842512754627667923198877020277550318137111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16048200842512754627667923198877020277550318137111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16048200842512754627667923198877020277550318137111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH4)) = q11EdgeS004G020082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F00AtanDown ^ 2) 3 2 q11EdgeS004G020082F00AtanH4 q11EdgeS004G020082F00AtanH3 q11EdgeS004G020082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75243121fe5c4162 : q11EdgeS004G020082F00AtanH2 = N3.frac (135827131481600422273322716489728503975060487884718188744121509215891975877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanH2_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 2 4 = q11EdgeS004G020082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH2 = N3.frac (135827131481600422273322716489728503975060487884718188744121509215891975877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75243121fe5c4162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F00AtanH3 = N3.frac (16048200842512754627667923198877020277550318137111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_05a0ef6317fad3b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2742893218934939705625 : Int) * (16048200842512754627667923198877020277550318137111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-44018501267034220918238213495244348731154434940894206248433656727949375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH3) = N3.frac (-44018501267034220918238213495244348731154434940894206248433656727949375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-44018501267034220918238213495244348731154434940894206248433656727949375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135827131481600422273322716489728503975060487884718188744121509215891975877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH3)) = N3.frac (135827131481600422273322716489728503975060487884718188744121509215891975877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135827131481600422273322716489728503975060487884718188744121509215891975877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135827131481600422273322716489728503975060487884718188744121509215891975877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH3)) = q11EdgeS004G020082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F00AtanDown ^ 2) 2 3 q11EdgeS004G020082F00AtanH3 q11EdgeS004G020082F00AtanH2 q11EdgeS004G020082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22c8377f33880e0d : q11EdgeS004G020082F00AtanH1 = N3.frac (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanH1_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 1 5 = q11EdgeS004G020082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH1 = N3.frac (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22c8377f33880e0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F00AtanH2 = N3.frac (135827131481600422273322716489728503975060487884718188744121509215891975877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75243121fe5c4162
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2742893218934939705625 : Int) * (135827131481600422273322716489728503975060487884718188744121509215891975877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-74511863577653253672545738057821822812002310840275876126400425463341350145835934136848396241625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH2) = N3.frac (-74511863577653253672545738057821822812002310840275876126400425463341350145835934136848396241625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-74511863577653253672545738057821822812002310840275876126400425463341350145835934136848396241625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH2)) = N3.frac (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH2)) = q11EdgeS004G020082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F00AtanDown ^ 2) 1 4 q11EdgeS004G020082F00AtanH2 q11EdgeS004G020082F00AtanH1 q11EdgeS004G020082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_644031afa4768b80 : q11EdgeS004G020082F00AtanH0 = N3.frac (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanH0_exact : hsum (-q11EdgeS004G020082F00AtanDown ^ 2) 0 6 = q11EdgeS004G020082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge8 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (-2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F00AtanH0 = N3.frac (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_644031afa4768b80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F00AtanH1 = N3.frac (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22c8377f33880e0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2742893218934939705625 : Int) * (164247466175177116583399034160882047355972241288941435657543002525920894834671814549357535505391477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-150171087066379730233624260082784362450311824224345679706870816197744474912958554743983719911064470325529726368921319375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH1) = N3.frac (-150171087066379730233624260082784362450311824224345679706870816197744474912958554743983719911064470325529726368921319375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-150171087066379730233624260082784362450311824224345679706870816197744474912958554743983719911064470325529726368921319375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH1)) = N3.frac (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F00AtanDown ^ 2)) * q11EdgeS004G020082F00AtanH1)) = q11EdgeS004G020082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F00AtanDown ^ 2) 0 5 q11EdgeS004G020082F00AtanH1 q11EdgeS004G020082F00AtanH0 q11EdgeS004G020082F00AtanH1_exact hBridge33
theorem q11EdgeS004G020082F00AtanP0_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eba6860fb2d72306 : q11EdgeS004G020082F00AtanP1 = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanP1_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP1 = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eba6860fb2d72306
  have hBridge2 : q11EdgeS004G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge10 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2742893218934939705625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00AtanP0 * (q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2742893218934939705625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2742893218934939705625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F00AtanP0 * (q11EdgeS004G020082F00AtanDown ^ 2)) = q11EdgeS004G020082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00AtanDown ^ 2) 0 q11EdgeS004G020082F00AtanP0 q11EdgeS004G020082F00AtanP1 q11EdgeS004G020082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_036098d4260d9b3b : q11EdgeS004G020082F00AtanP2 = N3.frac (7523463210479275080469570155654161656640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanP2_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP2 = N3.frac (7523463210479275080469570155654161656640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_036098d4260d9b3b
  have hBridge2 : q11EdgeS004G020082F00AtanP1 = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eba6860fb2d72306
  have hBridge3 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge10 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2742893218934939705625 : Int) * (2742893218934939705625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7523463210479275080469570155654161656640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00AtanP1 * (q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (7523463210479275080469570155654161656640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7523463210479275080469570155654161656640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7523463210479275080469570155654161656640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F00AtanP1 * (q11EdgeS004G020082F00AtanDown ^ 2)) = q11EdgeS004G020082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00AtanDown ^ 2) 1 q11EdgeS004G020082F00AtanP1 q11EdgeS004G020082F00AtanP2 q11EdgeS004G020082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e0f2d04864ba703 : q11EdgeS004G020082F00AtanP3 = N3.frac (20636056222930094627062399094216622469572802304346998263916015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanP3_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP3 = N3.frac (20636056222930094627062399094216622469572802304346998263916015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e0f2d04864ba703
  have hBridge2 : q11EdgeS004G020082F00AtanP2 = N3.frac (7523463210479275080469570155654161656640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_036098d4260d9b3b
  have hBridge3 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge10 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7523463210479275080469570155654161656640625 : Int) * (2742893218934939705625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20636056222930094627062399094216622469572802304346998263916015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00AtanP2 * (q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (20636056222930094627062399094216622469572802304346998263916015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20636056222930094627062399094216622469572802304346998263916015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20636056222930094627062399094216622469572802304346998263916015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F00AtanP2 * (q11EdgeS004G020082F00AtanDown ^ 2)) = q11EdgeS004G020082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00AtanDown ^ 2) 2 q11EdgeS004G020082F00AtanP2 q11EdgeS004G020082F00AtanP3 q11EdgeS004G020082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40fac4a2f61b9835 : q11EdgeS004G020082F00AtanP4 = N3.frac (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanP4_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP4 = N3.frac (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40fac4a2f61b9835
  have hBridge2 : q11EdgeS004G020082F00AtanP3 = N3.frac (20636056222930094627062399094216622469572802304346998263916015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e0f2d04864ba703
  have hBridge3 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge10 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20636056222930094627062399094216622469572802304346998263916015625 : Int) * (2742893218934939705625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00AtanP3 * (q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F00AtanP3 * (q11EdgeS004G020082F00AtanDown ^ 2)) = q11EdgeS004G020082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00AtanDown ^ 2) 3 q11EdgeS004G020082F00AtanP3 q11EdgeS004G020082F00AtanP4 q11EdgeS004G020082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_df118692da5d7b30 : q11EdgeS004G020082F00AtanP5 = N3.frac (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanP5_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP5 = N3.frac (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df118692da5d7b30
  have hBridge2 : q11EdgeS004G020082F00AtanP4 = N3.frac (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40fac4a2f61b9835
  have hBridge3 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge10 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56602498679435120970994905783915230362310806449532309762685517594112556958160400390625 : Int) * (2742893218934939705625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00AtanP4 * (q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F00AtanP4 * (q11EdgeS004G020082F00AtanDown ^ 2)) = q11EdgeS004G020082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00AtanDown ^ 2) 4 q11EdgeS004G020082F00AtanP4 q11EdgeS004G020082F00AtanP5 q11EdgeS004G020082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9963ac8ea6e7d1e3 : q11EdgeS004G020082F00AtanP6 = N3.frac (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanP6_exact : (q11EdgeS004G020082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G020082F00AtanP6 = N3.frac (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9963ac8ea6e7d1e3
  have hBridge2 : q11EdgeS004G020082F00AtanP5 = N3.frac (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df118692da5d7b30
  have hBridge3 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52372638075 : Int) * (52372638075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2742893218934939705625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F00AtanDown ^ 2) = (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanDown) := pow_two q11EdgeS004G020082F00AtanDown
  have hBridge10 : (q11EdgeS004G020082F00AtanDown ^ 2) = N3.frac (2742893218934939705625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155254609802596472835342025029158300224678309153425759196627384784162520638067224223188393463993072509765625 : Int) * (2742893218934939705625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F00AtanP5 * (q11EdgeS004G020082F00AtanDown ^ 2)) = N3.frac (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F00AtanP5 * (q11EdgeS004G020082F00AtanDown ^ 2)) = q11EdgeS004G020082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F00AtanDown ^ 2) 5 q11EdgeS004G020082F00AtanP5 q11EdgeS004G020082F00AtanP6 q11EdgeS004G020082F00AtanP5_exact hBridge19
def q11EdgeS004G020082F00AtanSeries : QI := ⟨((163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825 : Rat) / (1001 * 2 ^ 520)), ((163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G020082F00AtanShifted : QI := ⟨((479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461 : Rat) / (477313995361328125 * 2 ^ 520)), ((479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G020082F00AtanPositive : QI := ⟨((2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G020082F00AtanValue : QI := ⟨((1405418854473 : Rat) / 1099511627776), ((1405418854475 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7b5f9f071288deed : q11EdgeS004G020082F00AtanSeries.lo = N3.frac (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e3cd71397a8cc40 : q11EdgeS004G020082F00AtanSeries.hi = N3.frac (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanSeries_exact : atser q11EdgeS004G020082F00AtanRatio = q11EdgeS004G020082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082F00AtanRatio q11EdgeS004G020082F00AtanDown q11EdgeS004G020082F00AtanUp q11EdgeS004G020082F00AtanH0 q11EdgeS004G020082F00AtanP6 q11EdgeS004G020082F00AtanSeries
    q11EdgeS004G020082F00AtanDown_exact q11EdgeS004G020082F00AtanUp_exact q11EdgeS004G020082F00AtanH0_exact q11EdgeS004G020082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F00AtanDown = N3.frac (52372638075) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082F00AtanUp = N3.frac (13093159519) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G020082F00AtanH0 = N3.frac (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_644031afa4768b80
  have hBridge7 : q11EdgeS004G020082F00AtanP6 = N3.frac (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9963ac8ea6e7d1e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52372638075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52372638075 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (52372638075 : Int) * (198683069525625581673272151984149129960937034223625864808253899637432122420383813431738708482659548550239014515532635670577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (10405556491895650526935635316842235520270294181257846031811560758418606269901854463448775097330260949664558861966662193825964147419275 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanH0) = N3.frac (10405556491895650526935635316842235520270294181257846031811560758418606269901854463448775097330260949664558861966662193825964147419275) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52372638075 : Int) * (425846816435931883316544656836202535911630653662224946087157004461142715290858133157381320552890751670160728831350803375244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) = N3.frac (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) / (13 : Rat)) = N3.frac (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((10405556491895650526935635316842235520270294181257846031811560758418606269901854463448775097330260949664558861966662193825964147419275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanH0) - ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) / (13 : Rat))) = N3.frac (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((10405556491895650526935635316842235520270294181257846031811560758418606269901854463448775097330260949664558861966662193825964147419275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22302721192590021950290523972057509970697022407327380400659061200344587828850881364021688916082106232236029628162553338532149791717529296875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (163534096836646573789524413447708626586156399527619713119695559097062416232039589589994473235141436136945837551298006154288855765775744527770633637308207110575 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanH0) + ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) / (13 : Rat))) = N3.frac (163534096836646573789524413447708626586156399527619713119695559097062416232039589589994473235141436136945837551298006154288855765775744527770633637308207110575) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13093159519 : Int) * 1099511627776 - (52372638075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G020082F00AtanUp - q11EdgeS004G020082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((163534096836646573789524413447708626586156399527619713119695559097062416232039589589994473235141436136945837551298006154288855765775744527770633637308207110575 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanH0) + ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F00AtanUp - q11EdgeS004G020082F00AtanDown)) = N3.frac (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082F00AtanSeries.lo = N3.frac (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b5f9f071288deed
  have hBridge52 : q11EdgeS004G020082F00AtanSeries.hi = N3.frac (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e3cd71397a8cc40
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanH0) - ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) / (13 : Rat))) = q11EdgeS004G020082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanH0) + ((q11EdgeS004G020082F00AtanDown * q11EdgeS004G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F00AtanUp - q11EdgeS004G020082F00AtanDown)) = q11EdgeS004G020082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34bbd4432a0d8fa4 : q11EdgeS004G020082F00AtanShifted.lo = N3.frac (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82758242831da994 : q11EdgeS004G020082F00AtanShifted.hi = N3.frac (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanShifted_exact : atanS q11EdgeS004G020082F00AtanReduced = q11EdgeS004G020082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082F00AtanReduced q11EdgeS004G020082F00AtanRatio q11EdgeS004G020082F00AtanIndex q11EdgeS004G020082F00AtanSeries q11EdgeS004G020082F00AtanShifted
    q11EdgeS004G020082F00AtanIndex_exact q11EdgeS004G020082F00AtanRatio_exact q11EdgeS004G020082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082F00AtanSeries.lo = N3.frac (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b5f9f071288deed
  have hBridge9 : q11EdgeS004G020082F00AtanSeries.hi = N3.frac (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e3cd71397a8cc40
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (163534096836646570354905349788845246241415707830763177632354108368645834530544164736927947592105706077605744474653646389940293028742530393819565712808695391825 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G020082F00AtanSeries.lo) = N3.frac (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (163534096839771444088390721671321605413179358999674059860503195219072432348624586700553058620881862546112393014428992912341383795294087951425601210899803576751 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G020082F00AtanSeries.hi) = N3.frac (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082F00AtanShifted.lo = N3.frac (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34bbd4432a0d8fa4
  have hBridge21 : q11EdgeS004G020082F00AtanShifted.hi = N3.frac (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82758242831da994
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G020082F00AtanSeries.lo) = q11EdgeS004G020082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G020082F00AtanSeries.hi) = q11EdgeS004G020082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2205da7102909024 : q11EdgeS004G020082F00AtanPositive.lo = N3.frac (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d00fd8317cf2003b : q11EdgeS004G020082F00AtanPositive.hi = N3.frac (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F00AtanPositive_exact : atanP q11EdgeS004G020082F00AtanMagnitude = q11EdgeS004G020082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082F00AtanMagnitude q11EdgeS004G020082F00AtanReduced q11EdgeS004G020082F00AtanShifted q11EdgeS004G020082F00AtanPositive
    q11EdgeS004G020082F00AtanReduced_exact q11EdgeS004G020082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F00AtanMagnitude = N3.frac (4932343203772037895263) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (1 : Int) * 1485718485850000000000 < (4932343203772037895263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3446624717922037895262 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082F00AtanShifted.lo = N3.frac (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34bbd4432a0d8fa4
  have hBridge24 : q11EdgeS004G020082F00AtanShifted.hi = N3.frac (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82758242831da994
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (479335516941113479656711076595577308503071624212534619502362578292547874403276563396052699723940274229268461371858159366433652379962043395620616356907276414595838534127486587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F00AtanShifted.hi) = N3.frac (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (479335516939623423742615658456945917217909397598158858070365378477813393291328416630215106761981765653504124432963190126276828089565148036342321503659240723629048047639427461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F00AtanShifted.lo) = N3.frac (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082F00AtanPositive.lo = N3.frac (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2205da7102909024
  have hBridge46 : q11EdgeS004G020082F00AtanPositive.hi = N3.frac (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d00fd8317cf2003b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F00AtanShifted.hi) = q11EdgeS004G020082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F00AtanShifted.lo) = q11EdgeS004G020082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082F00AtanValue_exact : atanI q11EdgeS004G020082F00AtanArgument = q11EdgeS004G020082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082F00AtanArgument q11EdgeS004G020082F00AtanMagnitude q11EdgeS004G020082F00AtanPositive q11EdgeS004G020082F00AtanValue
    q11EdgeS004G020082F00AtanMagnitude_exact q11EdgeS004G020082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F00AtanArgument = N3.frac (4932343203772037895263) (1485718485850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1485718485850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485718485849999999999 rfl
  have hInt7 : (0 : Int) * 1485718485850000000000 ≤ (4932343203772037895263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932343203772037895263 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F00AtanPositive.lo = N3.frac (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2205da7102909024
  have hBridge10 : q11EdgeS004G020082F00AtanPositive.hi = N3.frac (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d00fd8317cf2003b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1405418854473 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1344823480558841332193444865020744850880623657785118314135858900379609655031718790696506182710236673065050556033378539992603549658362041060248819618473348630328577462766665728 rfl
  have hInt13 : (2094150369554497290340285437611689186711309799557679442485168791337742920506134731338236850020491653713695630405681073345814038226674856094057580529605495156902485880555403653 : Int) * 1099511627776 < ((1405418854473 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 293508518693177673748156578241468524803805686259435613000528429352505310068820824022570498498878357588968229372465275547509687242853598162942108440009339369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G020082F00AtanPositive.lo) = N3.frac (1405418854473) 1099511627776 := root129_rdn_cert (1405418854473 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1405418854475 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1344825293897956563117279640945529948584412889412379916812543626748040679312719758138469226991742627044753942583956128589905686370627669160588242786826414979257458715938258943 rfl
  have hInt17 : (2094150369555987346262572515746580673026180033388366270795588137872700171253764814752735017807952860363055350750621617739240956444100970531036441567359609043985231007335876219 : Int) * 1099511627776 ≤ (1405418854475 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 293506705354062442824321802316683427100016454632174010323843702984074285787819856580607454217372403609264842821887686950207550530587970062602685271656273020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G020082F00AtanPositive.hi) = N3.frac (1405418854475) 1099511627776 := root129_rup_cert (1405418854475 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082F00AtanValue.lo = N3.frac (1405418854473) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082F00AtanValue.hi = N3.frac (1405418854475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1405418854473 : Int) * 1099511627776 = (1405418854473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082F00AtanPositive.lo) = q11EdgeS004G020082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1405418854475 : Int) * 1099511627776 = (1405418854475 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082F00AtanPositive.hi) = q11EdgeS004G020082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082F00 : EV := ⟨⟨((1052142362127 : Rat) / 1099511627776), ((263035590533 : Rat) / 274877906944)⟩, ⟨((2171140376491 : Rat) / 2199023255552), ((2171140376493 : Rat) / 2199023255552)⟩, ⟨((1405418854473 : Rat) / 1099511627776), ((1405418854475 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082F00AtU_exact : edge q11EdgeS004G020082F00U q11EdgeS004G020082Y = q11EdgeS004G020082F00 := by
  refine q11Edge082_exact q11EdgeS004G020082F00U q11EdgeS004G020082Y q11EdgeS004G020082F00LogArgument q11EdgeS004G020082F00AtanArgument q11EdgeS004G020082F00LogValue q11EdgeS004G020082F00AtanValue q11EdgeS004G020082F00
    q11EdgeS004G020082F00LogArgument_exact q11EdgeS004G020082F00AtanArgument_exact q11EdgeS004G020082F00LogValue_exact q11EdgeS004G020082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F00U = N3.frac (14797029611316113685789) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (14797029611316113685789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14797029611316113685789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082F00LogValue.lo = N3.frac (2171140376491) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082F00LogValue.hi = N3.frac (2171140376493) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2171140376491 : Int) * (2199023255552 : Int) = (2171140376491 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) = N3.frac (2171140376491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2171140376493 : Int) * (2199023255552 : Int) = (2171140376493 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) = N3.frac (2171140376493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082F00AtanValue.lo = N3.frac (1405418854473) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082F00AtanValue.hi = N3.frac (1405418854475) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2171140376491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-27882879061 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) - (1 : Rat)) = N3.frac (-27882879061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14797029611316113685789 : Int) * (-27882879061 : Int) * (12661229138520553163865834127360000 : Int) = (-412583787114363034941381641364129 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) - (1 : Rat))) = N3.frac (-412583787114363034941381641364129) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1405418854473 : Int) * (9891585264469182159270182912 : Int) = (9787766120871876842376796875 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.lo) = N3.frac (9787766120871876842376796875) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-412583787114363034941381641364129 : Int) * 9891585264469182159270182912 + (9787766120871876842376796875 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (12115756847601639323300918358635871 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.lo)) = N3.frac (12115756847601639323300918358635871) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2171140376493 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-27882879059 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) - (1 : Rat)) = N3.frac (-27882879059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14797029611316113685789 : Int) * (-27882879059 : Int) * (12661229138520553163865834127360000 : Int) = (-412583787084768975718749413992551 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) - (1 : Rat))) = N3.frac (-412583787084768975718749413992551) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1405418854475 : Int) * (9891585264469182159270182912 : Int) = (9787766120885805453181640625 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.hi) = N3.frac (9787766120885805453181640625) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-412583787084768975718749413992551 : Int) * 9891585264469182159270182912 + (9787766120885805453181640625 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (12115756847649062004353750586007449 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.hi)) = N3.frac (12115756847649062004353750586007449) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1052142362127 : Int) * 12661229138520553163865834127360000 ≤ (12115756847601639323300918358635871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10480722000161848307688511578832896 rfl
  have hInt80 : (12115756847601639323300918358635871 : Int) * 1099511627776 < ((1052142362127 : Int)+1) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180507138358704856177322548527103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.lo))) = N3.frac (1052142362127) 1099511627776 := root129_rdn_cert (1052142362127 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1052142362132 : Int)-1) * 12661229138520553163865834127360000 < (12115756847649062004353750586007449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11977594683981271424580643847143423 rfl
  have hInt84 : (12115756847649062004353750586007449 : Int) * 1099511627776 ≤ (1052142362132 : Int) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683634454539281739285190280216576 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.hi))) = N3.frac (1052142362132) 1099511627776 := root129_rup_cert (1052142362132 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082F00.g.lo = N3.frac (1052142362127) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1052142362127 : Int) * 1099511627776 = (1052142362127 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.lo))) = q11EdgeS004G020082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082F00.g.hi = N3.frac (263035590533) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1052142362132 : Int) * 274877906944 = (263035590533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F00AtanValue.hi))) = q11EdgeS004G020082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082F00.l.lo = N3.frac (2171140376491) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2171140376491 : Int) * 2199023255552 = (2171140376491 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.lo) = q11EdgeS004G020082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082F00.l.hi = N3.frac (2171140376493) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2171140376493 : Int) * 2199023255552 = (2171140376493 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F00LogValue.hi) = q11EdgeS004G020082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082F00.a.lo = N3.frac (1405418854473) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1405418854473 : Int) * 1099511627776 = (1405418854473 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082F00AtanValue.lo = q11EdgeS004G020082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082F00.a.hi = N3.frac (1405418854475) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1405418854475 : Int) * 1099511627776 = (1405418854475 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082F00AtanValue.hi = q11EdgeS004G020082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082F00_exact : edge (q11EdgeS004G020082X + frequencyEdge 0) q11EdgeS004G020082Y = q11EdgeS004G020082F00 := by
  rw [q11EdgeS004G020082F00U_exact]
  exact q11EdgeS004G020082F00AtU_exact

end Li2Lean.P0.Q11Data
end
