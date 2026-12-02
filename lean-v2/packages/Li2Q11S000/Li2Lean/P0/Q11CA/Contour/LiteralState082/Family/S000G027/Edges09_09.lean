/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082F00U : Rat := ((908298645634664348469 : Rat) / 312639066994466405000)
def q11EdgeS000G027082F00LogArgument : Rat := ((825234330044790959160106134227580262643961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082F00AtanArgument : Rat := ((302766215211554782823 : Rat) / 5032123287500000000)
theorem q11EdgeS000G027082F00U_exact : q11EdgeS000G027082X + frequencyEdge 0 = q11EdgeS000G027082F00U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 2 + (1 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (908298645634664348469 : Int) * 312639066994466405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G027082X + frequencyEdge 0) = N3.frac (908298645634664348469) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082F00U = N3.frac (908298645634664348469) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908298645634664348469 : Int) * 312639066994466405000 = (908298645634664348469 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X + frequencyEdge 0) = q11EdgeS000G027082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082F00LogArgument_exact : q11EdgeS000G027082F00U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082F00LogArgument := by
  have hBridge1 : q11EdgeS000G027082F00U = N3.frac (908298645634664348469) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908298645634664348469 : Int) * (908298645634664348469 : Int) * (97743186211170453044118890673624025000000 : Int) = (825006429661765560891199884227580262643961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082F00U * q11EdgeS000G027082F00U) = N3.frac (825006429661765560891199884227580262643961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00U ^ 2) = (q11EdgeS000G027082F00U * q11EdgeS000G027082F00U) := pow_two q11EdgeS000G027082F00U
  have hBridge8 : (q11EdgeS000G027082F00U ^ 2) = N3.frac (825006429661765560891199884227580262643961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((825006429661765560891199884227580262643961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (825234330044790959160106134227580262643961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082F00U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (825234330044790959160106134227580262643961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082F00LogArgument = N3.frac (825234330044790959160106134227580262643961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825234330044790959160106134227580262643961 : Int) * 97743186211170453044118890673624025000000 = (825234330044790959160106134227580262643961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082F00U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082F00AtanArgument_exact : q11EdgeS000G027082F00U / q11EdgeS000G027082Y = q11EdgeS000G027082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G027082F00U = N3.frac (908298645634664348469) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908298645634664348469 : Int) * 62527813398893281 * (5032123287500000000 : Int) = (302766215211554782823 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082F00U / q11EdgeS000G027082Y) = N3.frac (302766215211554782823) (5032123287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082F00AtanArgument = N3.frac (302766215211554782823) (5032123287500000000) := rfl
  have hInt10 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302766215211554782823 : Int) * 5032123287500000000 = (302766215211554782823 : Int) * 5032123287500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082F00U / q11EdgeS000G027082Y) = q11EdgeS000G027082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082F00LogK : Int := 3
def q11EdgeS000G027082F00LogDown : Rat := ((145047633353 : Rat) / 137438953472)
def q11EdgeS000G027082F00LogUp : Rat := ((1160381066825 : Rat) / 1099511627776)
def q11EdgeS000G027082F00LogY : Rat := ((7608679881 : Rat) / 282486586825)
theorem q11EdgeS000G027082F00LogK_exact : logRed q11EdgeS000G027082F00LogArgument = q11EdgeS000G027082F00LogK := by
  have hBridge1 : q11EdgeS000G027082F00LogArgument = N3.frac (825234330044790959160106134227580262643961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10624566721146828648179313954071032338359 : Int) * 825234330044790959160106134227580262643961 + (89701978623853912847210372714803837534948 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082F00LogArgument.num = (825234330044790959160106134227580262643961 : Int) ∧ q11EdgeS000G027082F00LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-10624566721146828648179313954071032338359) (89701978623853912847210372714803837534948) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825234330044790959160106134227580262643961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825234330044790959160106134227580262643961 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825234330044790959160106134227580262643961 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781945489689363624352951125388992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825234330044790959160106134227580262643961 : Int) * 1 * (781945489689363624352951125388992200000000 : Int) = (825234330044790959160106134227580262643961 : Int) * 97743186211170453044118890673624025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082F00LogArgument / pow2z (3 : Int)) = N3.frac (825234330044790959160106134227580262643961) (781945489689363624352951125388992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781945489689363624352951125388992200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781945489689363624352951125388992199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825234330044790959160106134227580262643961 : Int) * 3 ≤ (4 : Int) * 781945489689363624352951125388992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652078968623081619931486098873228012068117 rfl
  have hBridge42 : (q11EdgeS000G027082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781945489689363624352951125388992200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781945489689363624352951125388992199999999 rfl
  have hInt45 : (2 : Int) * 781945489689363624352951125388992200000000 ≤ (825234330044790959160106134227580262643961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911812010755645628774416151904756387931883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G027082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825234330044790959160106134227580262643961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G027082F00LogDown_exact : rdn (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK) = q11EdgeS000G027082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogArgument = N3.frac (825234330044790959160106134227580262643961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781945489689363624352951125388992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825234330044790959160106134227580262643961 : Int) * 1 * (781945489689363624352951125388992200000000 : Int) = (825234330044790959160106134227580262643961 : Int) * 97743186211170453044118890673624025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK) = N3.frac (825234330044790959160106134227580262643961) (781945489689363624352951125388992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781945489689363624352951125388992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160381066824 : Int) * 781945489689363624352951125388992200000000 ≤ (825234330044790959160106134227580262643961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226075703440019853879361991136391846260736 rfl
  have hInt18 : (825234330044790959160106134227580262643961 : Int) * 1099511627776 < ((1160381066824 : Int)+1) * 781945489689363624352951125388992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555869786249343770473589134252600353739263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK)) = N3.frac (1160381066824) 1099511627776 := root129_rdn_cert (1160381066824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F00LogDown = N3.frac (145047633353) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160381066824 : Int) * 137438953472 = (145047633353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK)) = q11EdgeS000G027082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F00LogUp_exact : rup (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK) = q11EdgeS000G027082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogArgument = N3.frac (825234330044790959160106134227580262643961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781945489689363624352951125388992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825234330044790959160106134227580262643961 : Int) * 1 * (781945489689363624352951125388992200000000 : Int) = (825234330044790959160106134227580262643961 : Int) * 97743186211170453044118890673624025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK) = N3.frac (825234330044790959160106134227580262643961) (781945489689363624352951125388992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781945489689363624352951125388992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160381066825 : Int)-1) * 781945489689363624352951125388992200000000 < (825234330044790959160106134227580262643961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226075703440019853879361991136391846260735 rfl
  have hInt18 : (825234330044790959160106134227580262643961 : Int) * 1099511627776 ≤ (1160381066825 : Int) * 781945489689363624352951125388992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555869786249343770473589134252600353739264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK)) = N3.frac (1160381066825) 1099511627776 := root129_rup_cert (1160381066825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F00LogUp = N3.frac (1160381066825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160381066825 : Int) * 1099511627776 = (1160381066825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082F00LogArgument / pow2z q11EdgeS000G027082F00LogK)) = q11EdgeS000G027082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F00LogY_exact : logCoordinate q11EdgeS000G027082F00LogDown = q11EdgeS000G027082F00LogY := by
  have hBridge1 : q11EdgeS000G027082F00LogDown = N3.frac (145047633353) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((145047633353 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (7608679881 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082F00LogDown - (1 : Rat)) = N3.frac (7608679881) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((145047633353 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (282486586825 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082F00LogDown + (1 : Rat)) = N3.frac (282486586825) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7608679881 : Int) * 137438953472 * (282486586825 : Int) = (7608679881 : Int) * 137438953472 * (282486586825 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082F00LogDown - (1 : Rat)) / (q11EdgeS000G027082F00LogDown + (1 : Rat))) = N3.frac (7608679881) (282486586825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082F00LogDown = ((q11EdgeS000G027082F00LogDown - (1 : Rat)) / (q11EdgeS000G027082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082F00LogDown = N3.frac (7608679881) (282486586825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt23 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7608679881 : Int) * 282486586825 = (7608679881 : Int) * 282486586825 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082F00LogDown = q11EdgeS000G027082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082F00LogH0 : Rat := ((22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612 : Rat) / 22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375)
def q11EdgeS000G027082F00LogH1 : Rat := ((283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551 : Rat) / 851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125)
def q11EdgeS000G027082F00LogH2 : Rat := ((711770758446945102582199107081903394740656387112225494293356297843872 : Rat) / 3557009519757755837998110723093268266547456173253171513580181396484375)
def q11EdgeS000G027082F00LogH3 : Rat := ((6371423247849384330420171527776166966544240677 : Rat) / 44574796075851944136608347074721215721127734375)
def q11EdgeS000G027082F00LogH4 : Rat := ((79846037925654973359484 : Rat) / 718188045624344372225625)
def q11EdgeS000G027082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F00LogP1 : Rat := ((57892009531534174161 : Rat) / 79798671736038263580625)
def q11EdgeS000G027082F00LogP2 : Rat := ((3351484767599243671200937199016280053921 : Rat) / 6367828010835992019515478153531602245875390625)
def q11EdgeS000G027082F00LogP3 : Rat := ((194024188110647011165392692513881249196457937344195284935281 : Rat) / 508144217108250833999730103299038323792493739036167359082883056640625)
def q11EdgeS000G027082F00LogP4 : Rat := ((11232450147449756360861288214727796902042662497313904105851174454713670667474241 : Rat) / 40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625)
def q11EdgeS000G027082F00LogP5 : Rat := ((650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801 : Rat) / 3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625)
def q11EdgeS000G027082F00LogP6 : Rat := ((37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961 : Rat) / 258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625)
theorem q11EdgeS000G027082F00LogH6_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 6 0 = q11EdgeS000G027082F00LogH6 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082F00LogH5_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 5 1 = q11EdgeS000G027082F00LogH5 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57892009531534174161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79798671736038263580625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH6)) = q11EdgeS000G027082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 5 0 q11EdgeS000G027082F00LogH6 q11EdgeS000G027082F00LogH5 q11EdgeS000G027082F00LogH6_exact hBridge32
theorem q11EdgeS000G027082F00LogH4_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 4 2 = q11EdgeS000G027082F00LogH4 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH4 = N3.frac (79846037925654973359484) (718188045624344372225625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57892009531534174161 : Int) * (1 : Int) * (79798671736038263580625 : Int) = (5262909957412197651 : Int) * 79798671736038263580625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH5) = N3.frac (5262909957412197651) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (718188045624344372225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79798671736038263580625 + (5262909957412197651 : Int) * 9) * (718188045624344372225625 : Int) = (79846037925654973359484 : Int) * 9 * 79798671736038263580625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH5)) = N3.frac (79846037925654973359484) (718188045624344372225625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (718188045624344372225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (718188045624344372225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79846037925654973359484 : Int) * 718188045624344372225625 = (79846037925654973359484 : Int) * 718188045624344372225625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH5)) = q11EdgeS000G027082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 4 1 q11EdgeS000G027082F00LogH5 q11EdgeS000G027082F00LogH4 q11EdgeS000G027082F00LogH5_exact hBridge32
theorem q11EdgeS000G027082F00LogH3_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 3 3 = q11EdgeS000G027082F00LogH3 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH3 = N3.frac (6371423247849384330420171527776166966544240677) (44574796075851944136608347074721215721127734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F00LogH4 = N3.frac (79846037925654973359484) (718188045624344372225625) := rfl
  have hInt19 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (718188045624344372225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6367828010835992019515478153531602245875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57892009531534174161 : Int) * (79846037925654973359484 : Int) * (6367828010835992019515478153531602245875390625 : Int) = (513605287627472986384767749223531524121436 : Int) * 79798671736038263580625 * 718188045624344372225625 := rfl
  have hBridge23 : ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH4) = N3.frac (513605287627472986384767749223531524121436) (6367828010835992019515478153531602245875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6367828010835992019515478153531602245875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44574796075851944136608347074721215721127734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6367828010835992019515478153531602245875390625 + (513605287627472986384767749223531524121436 : Int) * 7) * (44574796075851944136608347074721215721127734375 : Int) = (6371423247849384330420171527776166966544240677 : Int) * 7 * 6367828010835992019515478153531602245875390625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH4)) = N3.frac (6371423247849384330420171527776166966544240677) (44574796075851944136608347074721215721127734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44574796075851944136608347074721215721127734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44574796075851944136608347074721215721127734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6371423247849384330420171527776166966544240677 : Int) * 44574796075851944136608347074721215721127734375 = (6371423247849384330420171527776166966544240677 : Int) * 44574796075851944136608347074721215721127734375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH4)) = q11EdgeS000G027082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 3 2 q11EdgeS000G027082F00LogH4 q11EdgeS000G027082F00LogH3 q11EdgeS000G027082F00LogH4_exact hBridge32
theorem q11EdgeS000G027082F00LogH2_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 2 4 = q11EdgeS000G027082F00LogH2 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH2 = N3.frac (711770758446945102582199107081903394740656387112225494293356297843872) (3557009519757755837998110723093268266547456173253171513580181396484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F00LogH3 = N3.frac (6371423247849384330420171527776166966544240677) (44574796075851944136608347074721215721127734375) := rfl
  have hInt19 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44574796075851944136608347074721215721127734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57892009531534174161 : Int) * (6371423247849384330420171527776166966544240677 : Int) * (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) = (368854495393934982576962463249741431165152461591191577320018546997 : Int) * 79798671736038263580625 * 44574796075851944136608347074721215721127734375 := rfl
  have hBridge23 : ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH3) = N3.frac (368854495393934982576962463249741431165152461591191577320018546997) (3557009519757755837998110723093268266547456173253171513580181396484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3557009519757755837998110723093268266547456173253171513580181396484375 + (368854495393934982576962463249741431165152461591191577320018546997 : Int) * 5) * (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) = (711770758446945102582199107081903394740656387112225494293356297843872 : Int) * 5 * 3557009519757755837998110723093268266547456173253171513580181396484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH3)) = N3.frac (711770758446945102582199107081903394740656387112225494293356297843872) (3557009519757755837998110723093268266547456173253171513580181396484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (711770758446945102582199107081903394740656387112225494293356297843872 : Int) * 3557009519757755837998110723093268266547456173253171513580181396484375 = (711770758446945102582199107081903394740656387112225494293356297843872 : Int) * 3557009519757755837998110723093268266547456173253171513580181396484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH3)) = q11EdgeS000G027082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 2 3 q11EdgeS000G027082F00LogH3 q11EdgeS000G027082F00LogH2 q11EdgeS000G027082F00LogH3_exact hBridge32
theorem q11EdgeS000G027082F00LogH1_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 1 5 = q11EdgeS000G027082F00LogH1 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH1 = N3.frac (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551) (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F00LogH2 = N3.frac (711770758446945102582199107081903394740656387112225494293356297843872) (3557009519757755837998110723093268266547456173253171513580181396484375) := rfl
  have hInt19 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3557009519757755837998110723093268266547456173253171513580181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283844635029112268276991976401277614061856961554988369412765088070137533631391504974365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57892009531534174161 : Int) * (711770758446945102582199107081903394740656387112225494293356297843872 : Int) * (283844635029112268276991976401277614061856961554988369412765088070137533631391504974365234375 : Int) = (41205839532277854184240173981310146067507759740065625820427133171013276462218848434591392 : Int) * 79798671736038263580625 * 3557009519757755837998110723093268266547456173253171513580181396484375 := rfl
  have hBridge23 : ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH2) = N3.frac (41205839532277854184240173981310146067507759740065625820427133171013276462218848434591392) (283844635029112268276991976401277614061856961554988369412765088070137533631391504974365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283844635029112268276991976401277614061856961554988369412765088070137533631391504974365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283844635029112268276991976401277614061856961554988369412765088070137533631391504974365234375 + (41205839532277854184240173981310146067507759740065625820427133171013276462218848434591392 : Int) * 3) * (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 : Int) = (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551 : Int) * 3 * 283844635029112268276991976401277614061856961554988369412765088070137533631391504974365234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH2)) = N3.frac (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551) (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551 : Int) * 851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 = (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551 : Int) * 851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH2)) = q11EdgeS000G027082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 1 4 q11EdgeS000G027082F00LogH2 q11EdgeS000G027082F00LogH1 q11EdgeS000G027082F00LogH2_exact hBridge32
theorem q11EdgeS000G027082F00LogH0_exact : hsum (q11EdgeS000G027082F00LogY ^ 2) 0 6 = q11EdgeS000G027082F00LogH0 := by
  have hBridge1 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt2 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge6 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge8 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F00LogH0 = N3.frac (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612) (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F00LogH1 = N3.frac (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551) (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125) := rfl
  have hInt19 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57892009531534174161 : Int) * (283968252547709101839544696923221544500059484834208566290226369469650573460778161519669008551 : Int) * (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) = (5479830927715026286321893282975616791507648492013131904759011959493877655814170530471638575945568059073810750237 : Int) * 79798671736038263580625 * 851533905087336804830975929203832842185570884664965108238295264210412600894174514923095703125 := rfl
  have hBridge23 : ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH1) = N3.frac (5479830927715026286321893282975616791507648492013131904759011959493877655814170530471638575945568059073810750237) (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 + (5479830927715026286321893282975616791507648492013131904759011959493877655814170530471638575945568059073810750237 : Int) * 1) * (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) = (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612 : Int) * 1 * 22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH1)) = N3.frac (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612) (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612 : Int) * 22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 = (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612 : Int) * 22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F00LogY ^ 2) * q11EdgeS000G027082F00LogH1)) = q11EdgeS000G027082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 0 5 q11EdgeS000G027082F00LogH1 q11EdgeS000G027082F00LogH0 q11EdgeS000G027082F00LogH1_exact hBridge32
theorem q11EdgeS000G027082F00LogP0_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F00LogP0 := by
  have hBridge1 : q11EdgeS000G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082F00LogP1_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F00LogP1 := by
  have hBridge1 : q11EdgeS000G027082F00LogP1 = N3.frac (57892009531534174161) (79798671736038263580625) := rfl
  have hBridge2 : q11EdgeS000G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt4 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge8 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge10 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57892009531534174161 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 1 * 79798671736038263580625 := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogP0 * (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57892009531534174161 : Int) * 79798671736038263580625 = (57892009531534174161 : Int) * 79798671736038263580625 := rfl
  have hBridge19 : (q11EdgeS000G027082F00LogP0 * (q11EdgeS000G027082F00LogY ^ 2)) = q11EdgeS000G027082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 0 q11EdgeS000G027082F00LogP0 q11EdgeS000G027082F00LogP1 q11EdgeS000G027082F00LogP0_exact hBridge19
theorem q11EdgeS000G027082F00LogP2_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F00LogP2 := by
  have hBridge1 : q11EdgeS000G027082F00LogP2 = N3.frac (3351484767599243671200937199016280053921) (6367828010835992019515478153531602245875390625) := rfl
  have hBridge2 : q11EdgeS000G027082F00LogP1 = N3.frac (57892009531534174161) (79798671736038263580625) := rfl
  have hBridge3 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt4 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge8 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge10 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge9.trans hBridge8
  have hInt11 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6367828010835992019515478153531602245875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57892009531534174161 : Int) * (57892009531534174161 : Int) * (6367828010835992019515478153531602245875390625 : Int) = (3351484767599243671200937199016280053921 : Int) * 79798671736038263580625 * 79798671736038263580625 := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogP1 * (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (3351484767599243671200937199016280053921) (6367828010835992019515478153531602245875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6367828010835992019515478153531602245875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6367828010835992019515478153531602245875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3351484767599243671200937199016280053921 : Int) * 6367828010835992019515478153531602245875390625 = (3351484767599243671200937199016280053921 : Int) * 6367828010835992019515478153531602245875390625 := rfl
  have hBridge19 : (q11EdgeS000G027082F00LogP1 * (q11EdgeS000G027082F00LogY ^ 2)) = q11EdgeS000G027082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 1 q11EdgeS000G027082F00LogP1 q11EdgeS000G027082F00LogP2 q11EdgeS000G027082F00LogP1_exact hBridge19
theorem q11EdgeS000G027082F00LogP3_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F00LogP3 := by
  have hBridge1 : q11EdgeS000G027082F00LogP3 = N3.frac (194024188110647011165392692513881249196457937344195284935281) (508144217108250833999730103299038323792493739036167359082883056640625) := rfl
  have hBridge2 : q11EdgeS000G027082F00LogP2 = N3.frac (3351484767599243671200937199016280053921) (6367828010835992019515478153531602245875390625) := rfl
  have hBridge3 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt4 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge8 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge10 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge9.trans hBridge8
  have hInt11 : (6367828010835992019515478153531602245875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508144217108250833999730103299038323792493739036167359082883056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3351484767599243671200937199016280053921 : Int) * (57892009531534174161 : Int) * (508144217108250833999730103299038323792493739036167359082883056640625 : Int) = (194024188110647011165392692513881249196457937344195284935281 : Int) * 6367828010835992019515478153531602245875390625 * 79798671736038263580625 := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogP2 * (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (194024188110647011165392692513881249196457937344195284935281) (508144217108250833999730103299038323792493739036167359082883056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508144217108250833999730103299038323792493739036167359082883056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508144217108250833999730103299038323792493739036167359082883056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194024188110647011165392692513881249196457937344195284935281 : Int) * 508144217108250833999730103299038323792493739036167359082883056640625 = (194024188110647011165392692513881249196457937344195284935281 : Int) * 508144217108250833999730103299038323792493739036167359082883056640625 := rfl
  have hBridge19 : (q11EdgeS000G027082F00LogP2 * (q11EdgeS000G027082F00LogY ^ 2)) = q11EdgeS000G027082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 2 q11EdgeS000G027082F00LogP2 q11EdgeS000G027082F00LogP3 q11EdgeS000G027082F00LogP2_exact hBridge19
theorem q11EdgeS000G027082F00LogP4_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F00LogP4 := by
  have hBridge1 : q11EdgeS000G027082F00LogP4 = N3.frac (11232450147449756360861288214727796902042662497313904105851174454713670667474241) (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625) := rfl
  have hBridge2 : q11EdgeS000G027082F00LogP3 = N3.frac (194024188110647011165392692513881249196457937344195284935281) (508144217108250833999730103299038323792493739036167359082883056640625) := rfl
  have hBridge3 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt4 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge8 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge10 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge9.trans hBridge8
  have hInt11 : (508144217108250833999730103299038323792493739036167359082883056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194024188110647011165392692513881249196457937344195284935281 : Int) * (57892009531534174161 : Int) * (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 : Int) = (11232450147449756360861288214727796902042662497313904105851174454713670667474241 : Int) * 508144217108250833999730103299038323792493739036167359082883056640625 * 79798671736038263580625 := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogP3 * (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (11232450147449756360861288214727796902042662497313904105851174454713670667474241) (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11232450147449756360861288214727796902042662497313904105851174454713670667474241 : Int) * 40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 = (11232450147449756360861288214727796902042662497313904105851174454713670667474241 : Int) * 40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 := rfl
  have hBridge19 : (q11EdgeS000G027082F00LogP3 * (q11EdgeS000G027082F00LogY ^ 2)) = q11EdgeS000G027082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 3 q11EdgeS000G027082F00LogP3 q11EdgeS000G027082F00LogP4 q11EdgeS000G027082F00LogP3_exact hBridge19
theorem q11EdgeS000G027082F00LogP5_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F00LogP5 := by
  have hBridge1 : q11EdgeS000G027082F00LogP5 = N3.frac (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801) (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625) := rfl
  have hBridge2 : q11EdgeS000G027082F00LogP4 = N3.frac (11232450147449756360861288214727796902042662497313904105851174454713670667474241) (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625) := rfl
  have hBridge3 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt4 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge8 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge10 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge9.trans hBridge8
  have hInt11 : (40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11232450147449756360861288214727796902042662497313904105851174454713670667474241 : Int) * (57892009531534174161 : Int) * (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 : Int) = (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801 : Int) * 40549233575587466896713139485896802008836708793569767058966441152876790518770214996337890625 * 79798671736038263580625 := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogP4 * (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801) (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801 : Int) * 3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 = (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801 : Int) * 3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 := rfl
  have hBridge19 : (q11EdgeS000G027082F00LogP4 * (q11EdgeS000G027082F00LogY ^ 2)) = q11EdgeS000G027082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 4 q11EdgeS000G027082F00LogP4 q11EdgeS000G027082F00LogP5 q11EdgeS000G027082F00LogP4_exact hBridge19
theorem q11EdgeS000G027082F00LogP6_exact : (q11EdgeS000G027082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F00LogP6 := by
  have hBridge1 : q11EdgeS000G027082F00LogP6 = N3.frac (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961) (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625) := rfl
  have hBridge2 : q11EdgeS000G027082F00LogP5 = N3.frac (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801) (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625) := rfl
  have hBridge3 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hInt4 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge8 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge10 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge9.trans hBridge8
  have hInt11 : (3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (650269110998643735220097872589677084693167499416639836820465043879205056462625199193019333675286801 : Int) * (57892009531534174161 : Int) * (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 : Int) = (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961 : Int) * 3235774979246245373114779883264400606835561379578793214521831596261999630210803951931617975820407833957672119140625 * 79798671736038263580625 := rfl
  have hBridge15 : (q11EdgeS000G027082F00LogP5 * (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961) (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961 : Int) * 258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 = (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961 : Int) * 258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 := rfl
  have hBridge19 : (q11EdgeS000G027082F00LogP5 * (q11EdgeS000G027082F00LogY ^ 2)) = q11EdgeS000G027082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00LogY ^ 2) 5 q11EdgeS000G027082F00LogP5 q11EdgeS000G027082F00LogP6 q11EdgeS000G027082F00LogP5_exact hBridge19
def q11EdgeS000G027082F00LogPositive : QI := ⟨((1172807212679 : Rat) / 549755813888), ((146600901585 : Rat) / 68719476736)⟩
theorem q11EdgeS000G027082F00LogPositive_exact : logPos q11EdgeS000G027082F00LogArgument q11EdgeS000G027082F00LogK = q11EdgeS000G027082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082F00LogArgument q11EdgeS000G027082F00LogK q11EdgeS000G027082F00LogDown q11EdgeS000G027082F00LogUp q11EdgeS000G027082F00LogY q11EdgeS000G027082F00LogH0 q11EdgeS000G027082F00LogP6 q11EdgeS000G027082F00LogPositive
    q11EdgeS000G027082F00LogDown_exact q11EdgeS000G027082F00LogUp_exact q11EdgeS000G027082F00LogY_exact q11EdgeS000G027082F00LogH0_exact q11EdgeS000G027082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00LogDown = N3.frac (145047633353) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G027082F00LogUp = N3.frac (1160381066825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082F00LogY = N3.frac (7608679881) (282486586825) := rfl
  have hBridge7 : q11EdgeS000G027082F00LogH0 = N3.frac (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612) (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375) := rfl
  have hBridge8 : q11EdgeS000G027082F00LogP6 = N3.frac (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961) (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (145047633353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145047633352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (282486586825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282486586824 rfl
  have hInt15 : (0 : Int) * 282486586825 ≤ (7608679881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7608679881 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G027082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7608679881 : Int) * (22655904685651432638089781076133779864640437305543565633557580185793491289131441834051797469318800405762778644734612 : Int) * (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) = (172381526167569684892260471545673620120572598625731177605052578814691179192363155447271652116692671422381890332848688908741172 : Int) * 282486586825 * 22650424854723717611803459182850804247848929657051552501652821173833997411475627663521325830742854837703704833984375 := rfl
  have hBridge21 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0) = N3.frac (172381526167569684892260471545673620120572598625731177605052578814691179192363155447271652116692671422381890332848688908741172) (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (172381526167569684892260471545673620120572598625731177605052578814691179192363155447271652116692671422381890332848688908741172 : Int) * (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) = (344763052335139369784520943091347240241145197251462355210105157629382358384726310894543304233385342844763780665697377817482344 : Int) * 1 * 6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) = N3.frac (344763052335139369784520943091347240241145197251462355210105157629382358384726310894543304233385342844763780665697377817482344) (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (72941015646775362725581755999613652511523908572137454520730169216439164877439320303239766126887763131351196118133235988360576494385302066802978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7608679881 : Int) * (37645385571995737004227262812113511370697622740784449064637998630380021163881693723345929217433361722273275704358548961 : Int) * (72941015646775362725581755999613652511523908572137454520730169216439164877439320303239766126887763131351196118133235988360576494385302066802978515625 : Int) = (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * 282486586825 * 258210545380557159576497906166075014707112575741099365101616517138288252166251576512316997254610314120535574629697237796843051910400390625 := rfl
  have hBridge31 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) = N3.frac (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641) (72941015646775362725581755999613652511523908572137454520730169216439164877439320303239766126887763131351196118133235988360576494385302066802978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (282486586825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7608679881 : Int) * (7608679881 : Int) * (79798671736038263580625 : Int) = (57892009531534174161 : Int) * 282486586825 * 282486586825 := rfl
  have hBridge36 : (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) = N3.frac (57892009531534174161) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G027082F00LogY ^ 2) = (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogY) := pow_two q11EdgeS000G027082F00LogY
  have hBridge38 : (q11EdgeS000G027082F00LogY ^ 2) = N3.frac (57892009531534174161) (79798671736038263580625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79798671736038263580625 - (57892009531534174161 : Int) * 1) * (79798671736038263580625 : Int) = (79740779726506729406464 : Int) * 1 * 79798671736038263580625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2)) = N3.frac (79740779726506729406464) (79798671736038263580625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (72941015646775362725581755999613652511523908572137454520730169216439164877439320303239766126887763131351196118133235988360576494385302066802978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79798671736038263580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72888098701152120380309623391503588568120143223265874807792201182351967657744497878419058375705299194279866571698180123369144320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79740779726506729406464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * 79798671736038263580625 * (72888098701152120380309623391503588568120143223265874807792201182351967657744497878419058375705299194279866571698180123369144320000000000000000000000 : Int) = (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * 72941015646775362725581755999613652511523908572137454520730169216439164877439320303239766126887763131351196118133235988360576494385302066802978515625 * (79740779726506729406464 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))) = N3.frac (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641) (72888098701152120380309623391503588568120143223265874807792201182351967657744497878419058375705299194279866571698180123369144320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72888098701152120380309623391503588568120143223265874807792201182351967657744497878419058375705299194279866571698180123369144320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) = (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * 1 * 72888098701152120380309623391503588568120143223265874807792201182351967657744497878419058375705299194279866571698180123369144320000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2)))) = N3.frac (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641) (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G027082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G027082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G027082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G027082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160381066825 : Int) * 137438953472 - (145047633353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G027082F00LogUp - q11EdgeS000G027082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160381066824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (145047633353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1160381066824 : Int) = (1 : Int) * 1099511627776 * (145047633353 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G027082F00LogUp - q11EdgeS000G027082F00LogDown) / q11EdgeS000G027082F00LogDown) = N3.frac (1) (1160381066824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((344763052335139369784520943091347240241145197251462355210105157629382358384726310894543304233385342844763780665697377817482344 : Int) * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 - (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * 6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375) * (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) = (1963691043863889999169171651438906294103484399517858172961582661148575506381891877243606015837823451996675818351455888247448941554584699645651522903 : Int) * 6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) = N3.frac (1963691043863889999169171651438906294103484399517858172961582661148575506381891877243606015837823451996675818351455888247448941554584699645651522903) (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G027082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1963691043863889999169171651438906294103484399517858172961582661148575506381891877243606015837823451996675818351455888247448941554584699645651522903 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000) * (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) = (77746961210481795958167575913570184534239883908584981811615841048218057971044476329528615204192075956814852075196148959690029394659713222805043615063 : Int) * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogK : Rat) * L2.lo)) = N3.frac (77746961210481795958167575913570184534239883908584981811615841048218057971044476329528615204192075956814852075196148959690029394659713222805043615063) (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((344763052335139369784520943091347240241145197251462355210105157629382358384726310894543304233385342844763780665697377817482344 : Int) * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 + (286431687814131641161831186510227557054491735082334715755780408727078022413980846897026151639935293794456182435718995489914153641 : Int) * 6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375) * (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 : Int) = (392738208772777999948407005413433915285429354507662657414113226262648987578690538939552412133157029158145624326265295167272261285204538125095966037 : Int) * 6398441207347049466533499517291727265181055487050010859259195624528455927913635145342688894525256717359358899209499359130859375 * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) = N3.frac (392738208772777999948407005413433915285429354507662657414113226262648987578690538939552412133157029158145624326265295167272261285204538125095966037) (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160381066824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((392738208772777999948407005413433915285429354507662657414113226262648987578690538939552412133157029158145624326265295167272261285204538125095966037 : Int) * 1160381066824 + (1 : Int) * 7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000) * (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 : Int) = (392738208779059393258334852814772344294617869958017892347974060127097697063174199198241874181550870418645823422736783613359429285204538125095966037 : Int) * 7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 * 1160381066824 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogUp - q11EdgeS000G027082F00LogDown) / q11EdgeS000G027082F00LogDown)) = N3.frac (392738208779059393258334852814772344294617869958017892347974060127097697063174199198241874181550870418645823422736783613359429285204538125095966037) (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G027082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1457761974023042407606192467830071771362402864465317496155844023647039353154889957568381167514105983885597331433963602467382886400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((392738208779059393258334852814772344294617869958017892347974060127097697063174199198241874181550870418645823422736783613359429285204538125095966037 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000) * (1457761974023042407606192467830071771362402864465317496155844023647039353154889957568381167514105983885597331433963602467382886400000000000000000000 : Int) = (3109878448420528117015976426970274725687198131757778739329852356101594790487605750001989860429944944149161358460877397532031895975547939358797025553 : Int) * 7288809870115212038030962339150358856812014322326587480779220118235196765774449787841905837570529919427986657169818012336914432000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogUp - q11EdgeS000G027082F00LogDown) / q11EdgeS000G027082F00LogDown)) + ((q11EdgeS000G027082F00LogK : Rat) * L2.hi)) = N3.frac (3109878448420528117015976426970274725687198131757778739329852356101594790487605750001989860429944944149161358460877397532031895975547939358797025553) (1457761974023042407606192467830071771362402864465317496155844023647039353154889957568381167514105983885597331433963602467382886400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345614425358 : Int) * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 ≤ (77746961210481795958167575913570184534239883908584981811615841048218057971044476329528615204192075956814852075196148959690029394659713222805043615063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4312317979130150124061405459801270716821115851750437205295629730163239236424597209650935465015870850199159009906727587104373935724469900594682789888 rfl
  have hInt114 : (77746961210481795958167575913570184534239883908584981811615841048218057971044476329528615204192075956814852075196148959690029394659713222805043615063 : Int) * 1099511627776 < ((2345614425358 : Int)+1) * 36444049350576060190154811695751794284060071611632937403896100591175983828872248939209529187852649597139933285849090061684572160000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32131731371445910066093406235950523567238955759882500198600470861012744592447651729558593722836778746940774275942362474580198224275530099405317210111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogK : Rat) * L2.lo))) = N3.frac (2345614425358) 1099511627776 := root129_rdn_cert (2345614425358 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1457761974023042407606192467830071771362402864465317496155844023647039353154889957568381167514105983885597331433963602467382886400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345614425360 : Int)-1) * 1457761974023042407606192467830071771362402864465317496155844023647039353154889957568381167514105983885597331433963602467382886400000000000000000000 < (3109878448420528117015976426970274725687198131757778739329852356101594790487605750001989860429944944149161358460877397532031895975547939358797025553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96023771725448816943259962293270583350162299532384410528673926522807394986901493898590837067114018658334516359211421059442080313455270966096560127 rfl
  have hInt118 : (3109878448420528117015976426970274725687198131757778739329852356101594790487605750001989860429944944149161358460877397532031895975547939358797025553 : Int) * 1099511627776 ≤ (2345614425360 : Int) * 1457761974023042407606192467830071771362402864465317496155844023647039353154889957568381167514105983885597331433963602467382886400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1361738202297593590662932505536801188012240564932933085627170097124231958167988463669790330446991965227262815074752181407940806086544729033903439872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogUp - q11EdgeS000G027082F00LogDown) / q11EdgeS000G027082F00LogDown)) + ((q11EdgeS000G027082F00LogK : Rat) * L2.hi))) = N3.frac (2345614425360) 1099511627776 := root129_rup_cert (2345614425360 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G027082F00LogPositive.lo = N3.frac (1172807212679) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G027082F00LogPositive.hi = N3.frac (146600901585) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345614425358 : Int) * 549755813888 = (1172807212679 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogK : Rat) * L2.lo))) = q11EdgeS000G027082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345614425360 : Int) * 68719476736 = (146600901585 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F00LogY * q11EdgeS000G027082F00LogP6) / ((1 : Rat) - (q11EdgeS000G027082F00LogY ^ 2))))) + ((q11EdgeS000G027082F00LogUp - q11EdgeS000G027082F00LogDown) / q11EdgeS000G027082F00LogDown)) + ((q11EdgeS000G027082F00LogK : Rat) * L2.hi))) = q11EdgeS000G027082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G027082F00LogValue : QI := ⟨((1172807212679 : Rat) / 549755813888), ((146600901585 : Rat) / 68719476736)⟩
theorem q11EdgeS000G027082F00LogValue_exact : logI q11EdgeS000G027082F00LogArgument = q11EdgeS000G027082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082F00LogArgument q11EdgeS000G027082F00LogK q11EdgeS000G027082F00LogPositive q11EdgeS000G027082F00LogValue q11EdgeS000G027082F00LogK_exact q11EdgeS000G027082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00LogArgument = N3.frac (825234330044790959160106134227580262643961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (825234330044790959160106134227580262643961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825234330044790959160106134227580262643960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F00LogPositive.lo = N3.frac (1172807212679) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G027082F00LogPositive.hi = N3.frac (146600901585) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G027082F00LogValue.lo = N3.frac (1172807212679) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G027082F00LogValue.hi = N3.frac (146600901585) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172807212679 : Int) * 549755813888 = (1172807212679 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G027082F00LogPositive.lo = q11EdgeS000G027082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (146600901585 : Int) * 68719476736 = (146600901585 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G027082F00LogPositive.hi = q11EdgeS000G027082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082F00AtanMagnitude : Rat := ((302766215211554782823 : Rat) / 5032123287500000000)
def q11EdgeS000G027082F00AtanReduced : Rat := ((5032123287500000000 : Rat) / 302766215211554782823)
def q11EdgeS000G027082F00AtanRatio : Rat := ((5032123287500000000 : Rat) / 302766215211554782823)
def q11EdgeS000G027082F00AtanDown : Rat := ((9137211797 : Rat) / 549755813888)
def q11EdgeS000G027082F00AtanUp : Rat := ((18274423595 : Rat) / 1099511627776)
def q11EdgeS000G027082F00AtanIndex : Nat := 0
theorem q11EdgeS000G027082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082F00AtanArgument = q11EdgeS000G027082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082F00AtanArgument = N3.frac (302766215211554782823) (5032123287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (0 : Int) * 5032123287500000000 ≤ (302766215211554782823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302766215211554782823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082F00AtanMagnitude = N3.frac (302766215211554782823) (5032123287500000000) := rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (302766215211554782823 : Int) * 5032123287500000000 = (302766215211554782823 : Int) * 5032123287500000000 := rfl
  have hBridge11 : q11EdgeS000G027082F00AtanArgument = q11EdgeS000G027082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082F00AtanMagnitude = q11EdgeS000G027082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G027082F00AtanMagnitude = N3.frac (302766215211554782823) (5032123287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (1 : Int) * 5032123287500000000 < (302766215211554782823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297734091924054782822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5032123287500000000 * (302766215211554782823 : Int) = (5032123287500000000 : Int) * 1 * (302766215211554782823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082F00AtanMagnitude) = N3.frac (5032123287500000000) (302766215211554782823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082F00AtanReduced = N3.frac (5032123287500000000) (302766215211554782823) := rfl
  have hInt14 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5032123287500000000 : Int) * 302766215211554782823 = (5032123287500000000 : Int) * 302766215211554782823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082F00AtanMagnitude) = q11EdgeS000G027082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082F00AtanIndex_exact : atIdx q11EdgeS000G027082F00AtanReduced = q11EdgeS000G027082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G027082F00AtanReduced = N3.frac (5032123287500000000) (302766215211554782823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (302766215211554782823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302766215211554782822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5032123287500000000 : Int) * 8 < (1 : Int) * 302766215211554782823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262509228911554782822 rfl
  have hBridge13 : q11EdgeS000G027082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082F00AtanIndex]
theorem q11EdgeS000G027082F00AtanRatio_exact : (q11EdgeS000G027082F00AtanReduced - (q11EdgeS000G027082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082F00AtanReduced * ((q11EdgeS000G027082F00AtanIndex : Rat) / 4)) = q11EdgeS000G027082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G027082F00AtanReduced = N3.frac (5032123287500000000) (302766215211554782823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5032123287500000000 : Int) * 1 - (0 : Int) * 302766215211554782823) * (302766215211554782823 : Int) = (5032123287500000000 : Int) * 302766215211554782823 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082F00AtanReduced - ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5032123287500000000) (302766215211554782823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5032123287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 302766215211554782823 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082F00AtanReduced * ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082F00AtanReduced * ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5032123287500000000 : Int) * 1 * (302766215211554782823 : Int) = (5032123287500000000 : Int) * 302766215211554782823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F00AtanReduced - ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F00AtanReduced * ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5032123287500000000) (302766215211554782823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082F00AtanRatio = N3.frac (5032123287500000000) (302766215211554782823) := rfl
  have hInt35 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (302766215211554782823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5032123287500000000 : Int) * 302766215211554782823 = (5032123287500000000 : Int) * 302766215211554782823 := rfl
  have hBridge38 : ((q11EdgeS000G027082F00AtanReduced - ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F00AtanReduced * ((q11EdgeS000G027082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082F00AtanDown_exact : rdn q11EdgeS000G027082F00AtanRatio = q11EdgeS000G027082F00AtanDown := by
  have hBridge1 : q11EdgeS000G027082F00AtanRatio = N3.frac (5032123287500000000) (302766215211554782823) := rfl
  have hInt2 : 0 < (302766215211554782823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18274423594 : Int) * 302766215211554782823 ≤ (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280523008955822874138 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 < ((18274423594 : Int)+1) * 302766215211554782823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22243206255731908684 rfl
  have hBridge5 : (rdn q11EdgeS000G027082F00AtanRatio) = N3.frac (18274423594) 1099511627776 := root129_rdn_cert (18274423594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18274423594 : Int) * 549755813888 = (9137211797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082F00AtanRatio) = q11EdgeS000G027082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082F00AtanUp_exact : rup q11EdgeS000G027082F00AtanRatio = q11EdgeS000G027082F00AtanUp := by
  have hBridge1 : q11EdgeS000G027082F00AtanRatio = N3.frac (5032123287500000000) (302766215211554782823) := rfl
  have hInt2 : 0 < (302766215211554782823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18274423595 : Int)-1) * 302766215211554782823 < (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280523008955822874137 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 ≤ (18274423595 : Int) * 302766215211554782823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22243206255731908685 rfl
  have hBridge5 : (rup q11EdgeS000G027082F00AtanRatio) = N3.frac (18274423595) 1099511627776 := root129_rup_cert (18274423595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F00AtanUp = N3.frac (18274423595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18274423595 : Int) * 1099511627776 = (18274423595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082F00AtanRatio) = q11EdgeS000G027082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082F00AtanH0 : Rat := ((1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G027082F00AtanH1 : Rat := ((1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G027082F00AtanH2 : Rat := ((2732552389725494293228868185467488844200138630575162782378627531369102091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G027082F00AtanH3 : Rat := ((9041098887359212827835203208599329010258841912975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G027082F00AtanH4 : Rat := ((3323794606185421106719103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G027082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F00AtanP1 : Rat := ((83488639423235969209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G027082F00AtanP2 : Rat := ((6970352912743111269339318734281596085681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G027082F00AtanP3 : Rat := ((581945280984712187256309055229329909536676531813658641796329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G027082F00AtanP4 : Rat := ((48585819728186375344910887669810848519238798250730145689042561251178861093233761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G027082F00AtanP5 : Rat := ((4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G027082F00AtanP6 : Rat := ((338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G027082F00AtanH6_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 6 0 = q11EdgeS000G027082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082F00AtanH5_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 5 1 = q11EdgeS000G027082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-83488639423235969209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH6)) = q11EdgeS000G027082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F00AtanDown ^ 2) 5 0 q11EdgeS000G027082F00AtanH6 q11EdgeS000G027082F00AtanH5 q11EdgeS000G027082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3345b7e733af96c8 : q11EdgeS000G027082F00AtanH4 = N3.frac (3323794606185421106719103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanH4_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 4 2 = q11EdgeS000G027082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH4 = N3.frac (3323794606185421106719103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3345b7e733af96c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83488639423235969209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-83488639423235969209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH5) = N3.frac (-83488639423235969209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-83488639423235969209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323794606185421106719103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH5)) = N3.frac (3323794606185421106719103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323794606185421106719103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323794606185421106719103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH5)) = q11EdgeS000G027082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F00AtanDown ^ 2) 4 1 q11EdgeS000G027082F00AtanH5 q11EdgeS000G027082F00AtanH4 q11EdgeS000G027082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e20fd66207d2c920 : q11EdgeS000G027082F00AtanH3 = N3.frac (9041098887359212827835203208599329010258841912975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanH3_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 3 3 = q11EdgeS000G027082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH3 = N3.frac (9041098887359212827835203208599329010258841912975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e20fd66207d2c920
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F00AtanH4 = N3.frac (3323794606185421106719103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3345b7e733af96c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83488639423235969209 : Int) * (3323794606185421106719103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-277499089392711221442384833238881980320099527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH4) = N3.frac (-277499089392711221442384833238881980320099527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-277499089392711221442384833238881980320099527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041098887359212827835203208599329010258841912975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH4)) = N3.frac (9041098887359212827835203208599329010258841912975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041098887359212827835203208599329010258841912975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041098887359212827835203208599329010258841912975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH4)) = q11EdgeS000G027082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F00AtanDown ^ 2) 3 2 q11EdgeS000G027082F00AtanH4 q11EdgeS000G027082F00AtanH3 q11EdgeS000G027082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f63973e8e112a7d4 : q11EdgeS000G027082F00AtanH2 = N3.frac (2732552389725494293228868185467488844200138630575162782378627531369102091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanH2_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 2 4 = q11EdgeS000G027082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH2 = N3.frac (2732552389725494293228868185467488844200138630575162782378627531369102091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f63973e8e112a7d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F00AtanH3 = N3.frac (9041098887359212827835203208599329010258841912975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e20fd66207d2c920
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83488639423235969209 : Int) * (9041098887359212827835203208599329010258841912975 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-107832720713793319059027198842646994100104480862058693146412251083825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH3) = N3.frac (-107832720713793319059027198842646994100104480862058693146412251083825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-107832720713793319059027198842646994100104480862058693146412251083825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732552389725494293228868185467488844200138630575162782378627531369102091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH3)) = N3.frac (2732552389725494293228868185467488844200138630575162782378627531369102091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732552389725494293228868185467488844200138630575162782378627531369102091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732552389725494293228868185467488844200138630575162782378627531369102091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH3)) = q11EdgeS000G027082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F00AtanDown ^ 2) 2 3 q11EdgeS000G027082F00AtanH3 q11EdgeS000G027082F00AtanH2 q11EdgeS000G027082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1931fdd1176dfa84 : q11EdgeS000G027082F00AtanH1 = N3.frac (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanH1_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 1 5 = q11EdgeS000G027082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH1 = N3.frac (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1931fdd1176dfa84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F00AtanH2 = N3.frac (2732552389725494293228868185467488844200138630575162782378627531369102091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f63973e8e112a7d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-83488639423235969209 : Int) * (2732552389725494293228868185467488844200138630575162782378627531369102091 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-228137081170893561223783790966398694884390427612484999587885816604899709875857123200453516019 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH2) = N3.frac (-228137081170893561223783790966398694884390427612484999587885816604899709875857123200453516019) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-228137081170893561223783790966398694884390427612484999587885816604899709875857123200453516019 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH2)) = N3.frac (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH2)) = q11EdgeS000G027082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F00AtanDown ^ 2) 1 4 q11EdgeS000G027082F00AtanH2 q11EdgeS000G027082F00AtanH1 q11EdgeS000G027082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01352b0354df7625 : q11EdgeS000G027082F00AtanH0 = N3.frac (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanH0_exact : hsum (-q11EdgeS000G027082F00AtanDown ^ 2) 0 6 = q11EdgeS000G027082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge8 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (-83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F00AtanH0 = N3.frac (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01352b0354df7625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F00AtanH1 = N3.frac (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1931fdd1176dfa84
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-83488639423235969209 : Int) * (1376482257164728182982442550263627737670140008747573870630341275475060157922177622383786829079821 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-114920630840907957012252806310810944011717204282980743151896430558492920516172025454851743631453109226865866559231589 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH1) = N3.frac (-114920630840907957012252806310810944011717204282980743151896430558492920516172025454851743631453109226865866559231589) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-114920630840907957012252806310810944011717204282980743151896430558492920516172025454851743631453109226865866559231589 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH1)) = N3.frac (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F00AtanDown ^ 2)) * q11EdgeS000G027082F00AtanH1)) = q11EdgeS000G027082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F00AtanDown ^ 2) 0 5 q11EdgeS000G027082F00AtanH1 q11EdgeS000G027082F00AtanH0 q11EdgeS000G027082F00AtanH1_exact hBridge33
theorem q11EdgeS000G027082F00AtanP0_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_25824afab6d26d33 : q11EdgeS000G027082F00AtanP1 = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanP1_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP1 = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_25824afab6d26d33
  have hBridge2 : q11EdgeS000G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge10 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (83488639423235969209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00AtanP0 * (q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83488639423235969209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (83488639423235969209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F00AtanP0 * (q11EdgeS000G027082F00AtanDown ^ 2)) = q11EdgeS000G027082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00AtanDown ^ 2) 0 q11EdgeS000G027082F00AtanP0 q11EdgeS000G027082F00AtanP1 q11EdgeS000G027082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_552d3f575726dac3 : q11EdgeS000G027082F00AtanP2 = N3.frac (6970352912743111269339318734281596085681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanP2_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP2 = N3.frac (6970352912743111269339318734281596085681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_552d3f575726dac3
  have hBridge2 : q11EdgeS000G027082F00AtanP1 = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_25824afab6d26d33
  have hBridge3 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge10 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83488639423235969209 : Int) * (83488639423235969209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6970352912743111269339318734281596085681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00AtanP1 * (q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (6970352912743111269339318734281596085681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6970352912743111269339318734281596085681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6970352912743111269339318734281596085681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F00AtanP1 * (q11EdgeS000G027082F00AtanDown ^ 2)) = q11EdgeS000G027082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00AtanDown ^ 2) 1 q11EdgeS000G027082F00AtanP1 q11EdgeS000G027082F00AtanP2 q11EdgeS000G027082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0654f90b093e086a : q11EdgeS000G027082F00AtanP3 = N3.frac (581945280984712187256309055229329909536676531813658641796329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanP3_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP3 = N3.frac (581945280984712187256309055229329909536676531813658641796329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0654f90b093e086a
  have hBridge2 : q11EdgeS000G027082F00AtanP2 = N3.frac (6970352912743111269339318734281596085681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_552d3f575726dac3
  have hBridge3 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge10 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6970352912743111269339318734281596085681 : Int) * (83488639423235969209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (581945280984712187256309055229329909536676531813658641796329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00AtanP2 * (q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (581945280984712187256309055229329909536676531813658641796329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581945280984712187256309055229329909536676531813658641796329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (581945280984712187256309055229329909536676531813658641796329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F00AtanP2 * (q11EdgeS000G027082F00AtanDown ^ 2)) = q11EdgeS000G027082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00AtanDown ^ 2) 2 q11EdgeS000G027082F00AtanP2 q11EdgeS000G027082F00AtanP3 q11EdgeS000G027082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa258fc3109d9eb5 : q11EdgeS000G027082F00AtanP4 = N3.frac (48585819728186375344910887669810848519238798250730145689042561251178861093233761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanP4_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP4 = N3.frac (48585819728186375344910887669810848519238798250730145689042561251178861093233761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa258fc3109d9eb5
  have hBridge2 : q11EdgeS000G027082F00AtanP3 = N3.frac (581945280984712187256309055229329909536676531813658641796329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0654f90b093e086a
  have hBridge3 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge10 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581945280984712187256309055229329909536676531813658641796329 : Int) * (83488639423235969209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (48585819728186375344910887669810848519238798250730145689042561251178861093233761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00AtanP3 * (q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (48585819728186375344910887669810848519238798250730145689042561251178861093233761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48585819728186375344910887669810848519238798250730145689042561251178861093233761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (48585819728186375344910887669810848519238798250730145689042561251178861093233761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F00AtanP3 * (q11EdgeS000G027082F00AtanDown ^ 2)) = q11EdgeS000G027082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00AtanDown ^ 2) 3 q11EdgeS000G027082F00AtanP3 q11EdgeS000G027082F00AtanP4 q11EdgeS000G027082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79f0d1abba7dee39 : q11EdgeS000G027082F00AtanP5 = N3.frac (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanP5_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP5 = N3.frac (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79f0d1abba7dee39
  have hBridge2 : q11EdgeS000G027082F00AtanP4 = N3.frac (48585819728186375344910887669810848519238798250730145689042561251178861093233761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa258fc3109d9eb5
  have hBridge3 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge10 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48585819728186375344910887669810848519238798250730145689042561251178861093233761 : Int) * (83488639423235969209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00AtanP4 * (q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F00AtanP4 * (q11EdgeS000G027082F00AtanDown ^ 2)) = q11EdgeS000G027082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00AtanDown ^ 2) 4 q11EdgeS000G027082F00AtanP4 q11EdgeS000G027082F00AtanP5 q11EdgeS000G027082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_109a1a8d637417d3 : q11EdgeS000G027082F00AtanP6 = N3.frac (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanP6_exact : (q11EdgeS000G027082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G027082F00AtanP6 = N3.frac (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_109a1a8d637417d3
  have hBridge2 : q11EdgeS000G027082F00AtanP5 = N3.frac (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79f0d1abba7dee39
  have hBridge3 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9137211797 : Int) * (9137211797 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83488639423235969209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F00AtanDown ^ 2) = (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanDown) := pow_two q11EdgeS000G027082F00AtanDown
  have hBridge10 : (q11EdgeS000G027082F00AtanDown ^ 2) = N3.frac (83488639423235969209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4056363984368896918362479092726410338975334624691755880414067654550761800638571783348851148835265049 : Int) * (83488639423235969209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F00AtanP5 * (q11EdgeS000G027082F00AtanDown ^ 2)) = N3.frac (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F00AtanP5 * (q11EdgeS000G027082F00AtanDown ^ 2)) = q11EdgeS000G027082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F00AtanDown ^ 2) 5 q11EdgeS000G027082F00AtanP5 q11EdgeS000G027082F00AtanP6 q11EdgeS000G027082F00AtanP5_exact hBridge19
def q11EdgeS000G027082F00AtanSeries : QI := ⟨((44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Rat) / (6435 * 2 ^ 507)), ((44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G027082F00AtanShifted : QI := ⟨((44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Rat) / (6435 * 2 ^ 507)), ((44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G027082F00AtanPositive : QI := ⟨((79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353 : Rat) / (122737884521484375 * 2 ^ 507)), ((79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G027082F00AtanValue : QI := ⟨((854418042509 : Rat) / 549755813888), ((427209021255 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ed2ee7b0d58158ca : q11EdgeS000G027082F00AtanSeries.lo = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8ccf72fe18ac45a : q11EdgeS000G027082F00AtanSeries.hi = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanSeries_exact : atser q11EdgeS000G027082F00AtanRatio = q11EdgeS000G027082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082F00AtanRatio q11EdgeS000G027082F00AtanDown q11EdgeS000G027082F00AtanUp q11EdgeS000G027082F00AtanH0 q11EdgeS000G027082F00AtanP6 q11EdgeS000G027082F00AtanSeries
    q11EdgeS000G027082F00AtanDown_exact q11EdgeS000G027082F00AtanUp_exact q11EdgeS000G027082F00AtanH0_exact q11EdgeS000G027082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00AtanDown = N3.frac (9137211797) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082F00AtanUp = N3.frac (18274423595) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082F00AtanH0 = N3.frac (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01352b0354df7625
  have hBridge7 : q11EdgeS000G027082F00AtanP6 = N3.frac (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_109a1a8d637417d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9137211797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9137211797 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (9137211797 : Int) * (1248140635670936193487987737566238874400914422884062369697450038615945972800515460144149103211122674391527108866360699291 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (11404525340567557197172716133481577912096036572363701447683315813659727094987510990110002506387640682064451295979014278018894735927 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanH0) = N3.frac (11404525340567557197172716133481577912096036572363701447683315813659727094987510990110002506387640682064451295979014278018894735927) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9137211797 : Int) * (338660310060375620034228501555039986546640604472754470802528827851438283160392759278158408465013297879244825491917876241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) = N3.frac (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) / (13 : Rat)) = N3.frac (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((11404525340567557197172716133481577912096036572363701447683315813659727094987510990110002506387640682064451295979014278018894735927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanH0) - ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) / (13 : Rat))) = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((11404525340567557197172716133481577912096036572363701447683315813659727094987510990110002506387640682064451295979014278018894735927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3094410980259341897627942208202344209880685821907663115701358463276744044310567163229770214261264167144110900935958346944451215077 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (44808481720149686524084287814976485547435523531032551485641592418558171429883736538357423747604494375054257216106267163681626219860576244696588719193414859 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanH0) + ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) / (13 : Rat))) = N3.frac (44808481720149686524084287814976485547435523531032551485641592418558171429883736538357423747604494375054257216106267163681626219860576244696588719193414859) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18274423595 : Int) * 549755813888 - (9137211797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G027082F00AtanUp - q11EdgeS000G027082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((44808481720149686524084287814976485547435523531032551485641592418558171429883736538357423747604494375054257216106267163681626219860576244696588719193414859 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanH0) + ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F00AtanUp - q11EdgeS000G027082F00AtanDown)) = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082F00AtanSeries.lo = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed2ee7b0d58158ca
  have hBridge52 : q11EdgeS000G027082F00AtanSeries.hi = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8ccf72fe18ac45a
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanH0) - ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) / (13 : Rat))) = q11EdgeS000G027082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanH0) + ((q11EdgeS000G027082F00AtanDown * q11EdgeS000G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F00AtanUp - q11EdgeS000G027082F00AtanDown)) = q11EdgeS000G027082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a1bc80817df3fc00 : q11EdgeS000G027082F00AtanShifted.lo = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6e4b7a9d9f8e0b3 : q11EdgeS000G027082F00AtanShifted.hi = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanShifted_exact : atanS q11EdgeS000G027082F00AtanReduced = q11EdgeS000G027082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082F00AtanReduced q11EdgeS000G027082F00AtanRatio q11EdgeS000G027082F00AtanIndex q11EdgeS000G027082F00AtanSeries q11EdgeS000G027082F00AtanShifted
    q11EdgeS000G027082F00AtanIndex_exact q11EdgeS000G027082F00AtanRatio_exact q11EdgeS000G027082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00AtanSeries.lo = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed2ee7b0d58158ca
  have hBridge5 : q11EdgeS000G027082F00AtanSeries.hi = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8ccf72fe18ac45a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082F00AtanSeries.lo) = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082F00AtanSeries.hi) = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082F00AtanShifted.lo = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1bc80817df3fc00
  have hBridge17 : q11EdgeS000G027082F00AtanShifted.hi = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6e4b7a9d9f8e0b3
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082F00AtanSeries.lo) = q11EdgeS000G027082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082F00AtanSeries.hi) = q11EdgeS000G027082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3fbd5f929b143766 : q11EdgeS000G027082F00AtanPositive.lo = N3.frac (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72729d5deeb8b8fe : q11EdgeS000G027082F00AtanPositive.hi = N3.frac (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F00AtanPositive_exact : atanP q11EdgeS000G027082F00AtanMagnitude = q11EdgeS000G027082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082F00AtanMagnitude q11EdgeS000G027082F00AtanReduced q11EdgeS000G027082F00AtanShifted q11EdgeS000G027082F00AtanPositive
    q11EdgeS000G027082F00AtanReduced_exact q11EdgeS000G027082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00AtanMagnitude = N3.frac (302766215211554782823) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (1 : Int) * 5032123287500000000 < (302766215211554782823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297734091924054782822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082F00AtanShifted.lo = N3.frac (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1bc80817df3fc00
  have hBridge24 : q11EdgeS000G027082F00AtanShifted.hi = N3.frac (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6e4b7a9d9f8e0b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (44808481722601890127756579075833489719032084221644395851858522271558497972265238874698389539288352989948491937104007190752701856864019570318685901315726539 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F00AtanShifted.hi) = N3.frac (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (44808481720149686524081224348106028798956871868246431164873810539594482843399192193478779771000626913562659743594148512156153550068649645933113712490488629 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F00AtanShifted.lo) = N3.frac (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082F00AtanPositive.lo = N3.frac (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fbd5f929b143766
  have hBridge46 : q11EdgeS000G027082F00AtanPositive.hi = N3.frac (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72729d5deeb8b8fe
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F00AtanShifted.hi) = q11EdgeS000G027082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F00AtanShifted.lo) = q11EdgeS000G027082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082F00AtanValue_exact : atanI q11EdgeS000G027082F00AtanArgument = q11EdgeS000G027082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082F00AtanArgument q11EdgeS000G027082F00AtanMagnitude q11EdgeS000G027082F00AtanPositive q11EdgeS000G027082F00AtanValue
    q11EdgeS000G027082F00AtanMagnitude_exact q11EdgeS000G027082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00AtanArgument = N3.frac (302766215211554782823) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (0 : Int) * 5032123287500000000 ≤ (302766215211554782823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302766215211554782823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F00AtanPositive.lo = N3.frac (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fbd5f929b143766
  have hBridge10 : q11EdgeS000G027082F00AtanPositive.hi = N3.frac (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72729d5deeb8b8fe
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1708836085018 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19462880172157937215447741856856057528488934416899596588561203954218812878346306844364915053401134232966069651699540014397746730249052133249840730335975106028751896444928 rfl
  have hInt13 : (79925804248186446161191405678168366559809138195259517187754363256836047776223758815264366384998968230583482180234429251833846181570894909256150454993703141159767960840353 : Int) * 1099511627776 < ((1708836085018 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31963556746327592407440138267864646925891171946106072162232204135865710998274984075248959566025607103132455280822064128532705041901271363571861113017624893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G027082F00AtanPositive.lo) = N3.frac (1708836085018) 1099511627776 := root129_rdn_cert (1708836085018 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1708836085020 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19462880454942009607009893468525672957009410706311973019987668399952747400953097037641520450036896700704760586723991906739278892150075459600722480082623887170034410192895 rfl
  have hInt17 : (79925804248233218233357018597161113515633752392052362895370668233001586052092633057123549261498158327690741773086923727377950948925980536255622740039018164825211919275871 : Int) * 1099511627776 ≤ (1708836085020 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31963556463543520015877986656195031497370695656693695730805739690131776475668193881972354169389844635393764345797612236191172880000248037220979363270976112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G027082F00AtanPositive.hi) = N3.frac (1708836085020) 1099511627776 := root129_rup_cert (1708836085020 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082F00AtanValue.lo = N3.frac (854418042509) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G027082F00AtanValue.hi = N3.frac (427209021255) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708836085018 : Int) * 549755813888 = (854418042509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082F00AtanPositive.lo) = q11EdgeS000G027082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708836085020 : Int) * 274877906944 = (427209021255 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082F00AtanPositive.hi) = q11EdgeS000G027082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082F00 : EV := ⟨⟨((9233041371 : Rat) / 34359738368), ((73864330969 : Rat) / 274877906944)⟩, ⟨((1172807212679 : Rat) / 1099511627776), ((146600901585 : Rat) / 137438953472)⟩, ⟨((854418042509 : Rat) / 549755813888), ((427209021255 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G027082F00AtU_exact : edge q11EdgeS000G027082F00U q11EdgeS000G027082Y = q11EdgeS000G027082F00 := by
  refine q11Edge082_exact q11EdgeS000G027082F00U q11EdgeS000G027082Y q11EdgeS000G027082F00LogArgument q11EdgeS000G027082F00AtanArgument q11EdgeS000G027082F00LogValue q11EdgeS000G027082F00AtanValue q11EdgeS000G027082F00
    q11EdgeS000G027082F00LogArgument_exact q11EdgeS000G027082F00AtanArgument_exact q11EdgeS000G027082F00LogValue_exact q11EdgeS000G027082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F00U = N3.frac (908298645634664348469) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (908298645634664348469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908298645634664348469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082F00LogValue.lo = N3.frac (1172807212679) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G027082F00LogValue.hi = N3.frac (146600901585) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172807212679 : Int) * (1099511627776 : Int) = (1172807212679 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) = N3.frac (1172807212679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (146600901585 : Int) * (137438953472 : Int) = (146600901585 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) = N3.frac (146600901585) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082F00AtanValue.lo = N3.frac (854418042509) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G027082F00AtanValue.hi = N3.frac (427209021255) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172807212679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73295584903 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) - (1 : Rat)) = N3.frac (73295584903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908298645634664348469 : Int) * (73295584903 : Int) * (343750289457455672946096865280000 : Int) = (66574280498395451073116767563507 : Int) * 312639066994466405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) - (1 : Rat))) = N3.frac (66574280498395451073116767563507) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (854418042509 : Int) * (1074219654554548977956552704 : Int) = (80616317418181946781328125 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.lo) = N3.frac (80616317418181946781328125) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((66574280498395451073116767563507 : Int) * 1074219654554548977956552704 + (80616317418181946781328125 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (92371502072213674043141767563507 : Int) * 343750289457455672946096865280000 * 1074219654554548977956552704 := rfl
  have hBridge57 : ((q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.lo)) = N3.frac (92371502072213674043141767563507) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((146600901585 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9161948113 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) - (1 : Rat)) = N3.frac (9161948113) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42968786182181959118262108160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908298645634664348469 : Int) * (9161948113 : Int) * (42968786182181959118262108160000 : Int) = (8321785062412968714843928988997 : Int) * 312639066994466405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) - (1 : Rat))) = N3.frac (8321785062412968714843928988997) (42968786182181959118262108160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (427209021255 : Int) * (537109827277274488978276352 : Int) = (40308158709138149546484375 : Int) * 62527813398893281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.hi) = N3.frac (40308158709138149546484375) (537109827277274488978276352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42968786182181959118262108160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42968786182181959118262108160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8321785062412968714843928988997 : Int) * 537109827277274488978276352 + (40308158709138149546484375 : Int) * 42968786182181959118262108160000) * (42968786182181959118262108160000 : Int) = (11546437759144020678562678988997 : Int) * 42968786182181959118262108160000 * 537109827277274488978276352 := rfl
  have hBridge77 : ((q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.hi)) = N3.frac (11546437759144020678562678988997) (42968786182181959118262108160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (295457323872 : Int) * 343750289457455672946096865280000 ≤ (92371502072213674043141767563507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208585920141634179568507061010432 rfl
  have hInt80 : (92371502072213674043141767563507 : Int) * 1099511627776 < ((295457323872 : Int)+1) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135164369315821493377589804269567 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.lo))) = N3.frac (295457323872) 1099511627776 := root129_rdn_cert (295457323872 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42968786182181959118262108160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((295457323876 : Int)-1) * 42968786182181959118262108160000 < (11546437759144020678562678988997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26152155317478125466045143580671 rfl
  have hInt84 : (11546437759144020678562678988997 : Int) * 1099511627776 ≤ (295457323876 : Int) * 42968786182181959118262108160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16816630864703833652216964579328 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.hi))) = N3.frac (295457323876) 1099511627776 := root129_rup_cert (295457323876 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082F00.g.lo = N3.frac (9233041371) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (295457323872 : Int) * 34359738368 = (9233041371 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.lo))) = q11EdgeS000G027082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082F00.g.hi = N3.frac (73864330969) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (295457323876 : Int) * 274877906944 = (73864330969 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F00AtanValue.hi))) = q11EdgeS000G027082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082F00.l.lo = N3.frac (1172807212679) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172807212679 : Int) * 1099511627776 = (1172807212679 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.lo) = q11EdgeS000G027082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082F00.l.hi = N3.frac (146600901585) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (146600901585 : Int) * 137438953472 = (146600901585 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F00LogValue.hi) = q11EdgeS000G027082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082F00.a.lo = N3.frac (854418042509) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854418042509 : Int) * 549755813888 = (854418042509 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G027082F00AtanValue.lo = q11EdgeS000G027082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082F00.a.hi = N3.frac (427209021255) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427209021255 : Int) * 274877906944 = (427209021255 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G027082F00AtanValue.hi = q11EdgeS000G027082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082F00_exact : edge (q11EdgeS000G027082X + frequencyEdge 0) q11EdgeS000G027082Y = q11EdgeS000G027082F00 := by
  rw [q11EdgeS000G027082F00U_exact]
  exact q11EdgeS000G027082F00AtU_exact

end Li2Lean.P0.Q11Data
end
