/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P03U : Rat := ((5566615257998467239 : Rat) / 3125335064501461250)
def q11EdgeS000G013082P03LogArgument : Rat := ((30992696404806694923476692673356283121 : Rat) / 9767719265402352951976003385251562500)
def q11EdgeS000G013082P03AtanArgument : Rat := ((1855538419332822413 : Rat) / 24700369375000000)
theorem q11EdgeS000G013082P03U_exact : q11EdgeS000G013082X - pinnedEdge 3 = q11EdgeS000G013082P03U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (20 : Int) * 12501340258005845000) * (3125335064501461250 : Int) = (5566615257998467239 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 3) = N3.frac (5566615257998467239) (3125335064501461250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P03U = N3.frac (5566615257998467239) (3125335064501461250) := rfl
  have hInt9 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5566615257998467239 : Int) * 3125335064501461250 = (5566615257998467239 : Int) * 3125335064501461250 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 3) = q11EdgeS000G013082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P03LogArgument_exact : q11EdgeS000G013082P03U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P03LogArgument := by
  have hBridge1 : q11EdgeS000G013082P03U = N3.frac (5566615257998467239) (3125335064501461250) := rfl
  have hInt2 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5566615257998467239 : Int) * (5566615257998467239 : Int) * (9767719265402352951976003385251562500 : Int) = (30987205430581341982461067673356283121 : Int) * 3125335064501461250 * 3125335064501461250 := rfl
  have hBridge6 : (q11EdgeS000G013082P03U * q11EdgeS000G013082P03U) = N3.frac (30987205430581341982461067673356283121) (9767719265402352951976003385251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03U ^ 2) = (q11EdgeS000G013082P03U * q11EdgeS000G013082P03U) := pow_two q11EdgeS000G013082P03U
  have hBridge8 : (q11EdgeS000G013082P03U ^ 2) = N3.frac (30987205430581341982461067673356283121) (9767719265402352951976003385251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((30987205430581341982461067673356283121 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 9767719265402352951976003385251562500) * (9767719265402352951976003385251562500 : Int) = (30992696404806694923476692673356283121 : Int) * 9767719265402352951976003385251562500 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P03U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (30992696404806694923476692673356283121) (9767719265402352951976003385251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P03LogArgument = N3.frac (30992696404806694923476692673356283121) (9767719265402352951976003385251562500) := rfl
  have hInt23 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30992696404806694923476692673356283121 : Int) * 9767719265402352951976003385251562500 = (30992696404806694923476692673356283121 : Int) * 9767719265402352951976003385251562500 := rfl
  have hBridge26 : ((q11EdgeS000G013082P03U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P03AtanArgument_exact : q11EdgeS000G013082P03U / q11EdgeS000G013082Y = q11EdgeS000G013082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P03U = N3.frac (5566615257998467239) (3125335064501461250) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24700369375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5566615257998467239 : Int) * 2500268051601169 * (24700369375000000 : Int) = (1855538419332822413 : Int) * 3125335064501461250 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P03U / q11EdgeS000G013082Y) = N3.frac (1855538419332822413) (24700369375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P03AtanArgument = N3.frac (1855538419332822413) (24700369375000000) := rfl
  have hInt10 : (24700369375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24700369375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1855538419332822413 : Int) * 24700369375000000 = (1855538419332822413 : Int) * 24700369375000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P03U / q11EdgeS000G013082Y) = q11EdgeS000G013082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P03LogK : Int := 2
def q11EdgeS000G013082P03LogDown : Rat := ((218044952123 : Rat) / 274877906944)
def q11EdgeS000G013082P03LogUp : Rat := ((872179808493 : Rat) / 1099511627776)
def q11EdgeS000G013082P03LogY : Rat := ((-56832954821 : Rat) / 492922859067)
theorem q11EdgeS000G013082P03LogK_exact : logRed q11EdgeS000G013082P03LogArgument = q11EdgeS000G013082P03LogK := by
  have hBridge1 : q11EdgeS000G013082P03LogArgument = N3.frac (30992696404806694923476692673356283121) (9767719265402352951976003385251562500) := rfl
  have hInt2 : (9767719265402352951976003385251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (945191456580350387344813782455295781 : Int) * 30992696404806694923476692673356283121 + (-2999065704311593541418060534313765493 : Int) * 9767719265402352951976003385251562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P03LogArgument.num = (30992696404806694923476692673356283121 : Int) ∧ q11EdgeS000G013082P03LogArgument.den = (9767719265402352951976003385251562500 : Nat) := N3.canonical hInt2 (945191456580350387344813782455295781) (-2999065704311593541418060534313765493) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 30992696404806694923476692673356283121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30992696404806694923476692673356283121 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30992696404806694923476692673356283121 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 9767719265402352951976003385251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9767719265402352951976003385251562500 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9767719265402352951976003385251562500 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30992696404806694923476692673356283121 : Int) * 1 * (39070877061609411807904013541006250000 : Int) = (30992696404806694923476692673356283121 : Int) * 9767719265402352951976003385251562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P03LogArgument / pow2z (2 : Int)) = N3.frac (30992696404806694923476692673356283121) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39070877061609411807904013541006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39070877061609411807904013541006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30992696404806694923476692673356283121 : Int) * 3 ≤ (4 : Int) * 39070877061609411807904013541006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63305419032017562461185976143956150637 rfl
  have hBridge42 : (q11EdgeS000G013082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (39070877061609411807904013541006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39070877061609411807904013541006249999 rfl
  have hInt45 : (2 : Int) * 39070877061609411807904013541006250000 ≤ (30992696404806694923476692673356283121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14836335091201261154622050938056349363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 122 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30992696404806694923476692673356283121 : Int) - (Nat.log2 9767719265402352951976003385251562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G013082P03LogDown_exact : rdn (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK) = q11EdgeS000G013082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogArgument = N3.frac (30992696404806694923476692673356283121) (9767719265402352951976003385251562500) := rfl
  have hInt10 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30992696404806694923476692673356283121 : Int) * 1 * (39070877061609411807904013541006250000 : Int) = (30992696404806694923476692673356283121 : Int) * 9767719265402352951976003385251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK) = N3.frac (30992696404806694923476692673356283121) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39070877061609411807904013541006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872179808492 : Int) * 39070877061609411807904013541006250000 ≤ (30992696404806694923476692673356283121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7419690012008096365854005592748568896 rfl
  have hInt18 : (30992696404806694923476692673356283121 : Int) * 1099511627776 < ((872179808492 : Int)+1) * 39070877061609411807904013541006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31651187049601315442050007948257681103 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK)) = N3.frac (872179808492) 1099511627776 := root129_rdn_cert (872179808492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P03LogDown = N3.frac (218044952123) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872179808492 : Int) * 274877906944 = (218044952123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK)) = q11EdgeS000G013082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P03LogUp_exact : rup (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK) = q11EdgeS000G013082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogArgument = N3.frac (30992696404806694923476692673356283121) (9767719265402352951976003385251562500) := rfl
  have hInt10 : (9767719265402352951976003385251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30992696404806694923476692673356283121 : Int) * 1 * (39070877061609411807904013541006250000 : Int) = (30992696404806694923476692673356283121 : Int) * 9767719265402352951976003385251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK) = N3.frac (30992696404806694923476692673356283121) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39070877061609411807904013541006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872179808493 : Int)-1) * 39070877061609411807904013541006250000 < (30992696404806694923476692673356283121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419690012008096365854005592748568895 rfl
  have hInt18 : (30992696404806694923476692673356283121 : Int) * 1099511627776 ≤ (872179808493 : Int) * 39070877061609411807904013541006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31651187049601315442050007948257681104 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK)) = N3.frac (872179808493) 1099511627776 := root129_rup_cert (872179808493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P03LogUp = N3.frac (872179808493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872179808493 : Int) * 1099511627776 = (872179808493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P03LogArgument / pow2z q11EdgeS000G013082P03LogK)) = q11EdgeS000G013082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P03LogY_exact : logCoordinate q11EdgeS000G013082P03LogDown = q11EdgeS000G013082P03LogY := by
  have hBridge1 : q11EdgeS000G013082P03LogDown = N3.frac (218044952123) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((218044952123 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-56832954821 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P03LogDown - (1 : Rat)) = N3.frac (-56832954821) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((218044952123 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492922859067 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P03LogDown + (1 : Rat)) = N3.frac (492922859067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56832954821 : Int) * 274877906944 * (492922859067 : Int) = (-56832954821 : Int) * 274877906944 * (492922859067 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P03LogDown - (1 : Rat)) / (q11EdgeS000G013082P03LogDown + (1 : Rat))) = N3.frac (-56832954821) (492922859067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P03LogDown = ((q11EdgeS000G013082P03LogDown - (1 : Rat)) / (q11EdgeS000G013082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P03LogDown = N3.frac (-56832954821) (492922859067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt23 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56832954821 : Int) * 492922859067 = (-56832954821 : Int) * 492922859067 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P03LogDown = q11EdgeS000G013082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P03LogH0 : Rat := ((327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588 : Rat) / 326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865)
def q11EdgeS000G013082P03LogH1 : Rat := ((450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603 : Rat) / 1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785)
def q11EdgeS000G013082P03LogH2 : Rat := ((1115094127053007780008019263204047626576846962746670756146924470498203488 : Rat) / 5522484205650559043956626653947697981601244894802967878538312226561165065)
def q11EdgeS000G013082P03LogH3 : Rat := ((656181792239304406434132510682804161089773812295 : Rat) / 4545760603807137948463287106091330284476466072317)
def q11EdgeS000G013082P03LogH4 : Rat := ((300196917520201492165972 : Rat) / 2672702394898640985215379)
def q11EdgeS000G013082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P03LogP1 : Rat := ((3229984753685827142041 : Rat) / 242972944990785544110489)
def q11EdgeS000G013082P03LogP2 : Rat := ((10432801509042893433442349470506125989645681 : Rat) / 59035851997495298031990741637549743954239819121)
def q11EdgeS000G013082P03LogP3 : Rat := ((33697789812439035855450528714971502529546151511563163158449174921 : Rat) / 14344114819871581932354874425838176575587649077410306178021590198860169)
def q11EdgeS000G013082P03LogP4 : Rat := ((108843347327087674435288909087435797700986311260775159450227894473672959990823921953761 : Rat) / 3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641)
def q11EdgeS000G013082P03LogP5 : Rat := ((351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201 : Rat) / 846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449)
def q11EdgeS000G013082P03LogP6 : Rat := ((1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241 : Rat) / 205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561)
theorem q11EdgeS000G013082P03LogH6_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 6 0 = q11EdgeS000G013082P03LogH6 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P03LogH5_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 5 1 = q11EdgeS000G013082P03LogH5 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3229984753685827142041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242972944990785544110489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH6)) = q11EdgeS000G013082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 5 0 q11EdgeS000G013082P03LogH6 q11EdgeS000G013082P03LogH5 q11EdgeS000G013082P03LogH6_exact hBridge32
theorem q11EdgeS000G013082P03LogH4_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 4 2 = q11EdgeS000G013082P03LogH4 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH4 = N3.frac (300196917520201492165972) (2672702394898640985215379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2672702394898640985215379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3229984753685827142041 : Int) * (1 : Int) * (2672702394898640985215379 : Int) = (3229984753685827142041 : Int) * 242972944990785544110489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH5) = N3.frac (3229984753685827142041) (2672702394898640985215379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2672702394898640985215379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2672702394898640985215379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2672702394898640985215379 + (3229984753685827142041 : Int) * 9) * (2672702394898640985215379 : Int) = (300196917520201492165972 : Int) * 9 * 2672702394898640985215379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH5)) = N3.frac (300196917520201492165972) (2672702394898640985215379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2672702394898640985215379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2672702394898640985215379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300196917520201492165972 : Int) * 2672702394898640985215379 = (300196917520201492165972 : Int) * 2672702394898640985215379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH5)) = q11EdgeS000G013082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 4 1 q11EdgeS000G013082P03LogH5 q11EdgeS000G013082P03LogH4 q11EdgeS000G013082P03LogH5_exact hBridge32
theorem q11EdgeS000G013082P03LogH3_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 3 3 = q11EdgeS000G013082P03LogH3 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH3 = N3.frac (656181792239304406434132510682804161089773812295) (4545760603807137948463287106091330284476466072317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P03LogH4 = N3.frac (300196917520201492165972) (2672702394898640985215379) := rfl
  have hInt19 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2672702394898640985215379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (649394371972448278351898158013047183496638010331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3229984753685827142041 : Int) * (300196917520201492165972 : Int) * (649394371972448278351898158013047183496638010331 : Int) = (969631466693732583176336095679568227590828852 : Int) * 242972944990785544110489 * 2672702394898640985215379 := rfl
  have hBridge23 : ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH4) = N3.frac (969631466693732583176336095679568227590828852) (649394371972448278351898158013047183496638010331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (649394371972448278351898158013047183496638010331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4545760603807137948463287106091330284476466072317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 649394371972448278351898158013047183496638010331 + (969631466693732583176336095679568227590828852 : Int) * 7) * (4545760603807137948463287106091330284476466072317 : Int) = (656181792239304406434132510682804161089773812295 : Int) * 7 * 649394371972448278351898158013047183496638010331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH4)) = N3.frac (656181792239304406434132510682804161089773812295) (4545760603807137948463287106091330284476466072317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4545760603807137948463287106091330284476466072317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4545760603807137948463287106091330284476466072317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656181792239304406434132510682804161089773812295 : Int) * 4545760603807137948463287106091330284476466072317 = (656181792239304406434132510682804161089773812295 : Int) * 4545760603807137948463287106091330284476466072317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH4)) = q11EdgeS000G013082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 3 2 q11EdgeS000G013082P03LogH4 q11EdgeS000G013082P03LogH3 q11EdgeS000G013082P03LogH4_exact hBridge32
theorem q11EdgeS000G013082P03LogH2_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 2 4 = q11EdgeS000G013082P03LogH2 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH2 = N3.frac (1115094127053007780008019263204047626576846962746670756146924470498203488) (5522484205650559043956626653947697981601244894802967878538312226561165065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P03LogH3 = N3.frac (656181792239304406434132510682804161089773812295) (4545760603807137948463287106091330284476466072317) := rfl
  have hInt19 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4545760603807137948463287106091330284476466072317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1104496841130111808791325330789539596320248978960593575707662445312233013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3229984753685827142041 : Int) * (656181792239304406434132510682804161089773812295 : Int) * (1104496841130111808791325330789539596320248978960593575707662445312233013 : Int) = (2119457184579194243338786482901606051319596757215436087852405037194095 : Int) * 242972944990785544110489 * 4545760603807137948463287106091330284476466072317 := rfl
  have hBridge23 : ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH3) = N3.frac (2119457184579194243338786482901606051319596757215436087852405037194095) (1104496841130111808791325330789539596320248978960593575707662445312233013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1104496841130111808791325330789539596320248978960593575707662445312233013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5522484205650559043956626653947697981601244894802967878538312226561165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1104496841130111808791325330789539596320248978960593575707662445312233013 + (2119457184579194243338786482901606051319596757215436087852405037194095 : Int) * 5) * (5522484205650559043956626653947697981601244894802967878538312226561165065 : Int) = (1115094127053007780008019263204047626576846962746670756146924470498203488 : Int) * 5 * 1104496841130111808791325330789539596320248978960593575707662445312233013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH3)) = N3.frac (1115094127053007780008019263204047626576846962746670756146924470498203488) (5522484205650559043956626653947697981601244894802967878538312226561165065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5522484205650559043956626653947697981601244894802967878538312226561165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5522484205650559043956626653947697981601244894802967878538312226561165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1115094127053007780008019263204047626576846962746670756146924470498203488 : Int) * 5522484205650559043956626653947697981601244894802967878538312226561165065 = (1115094127053007780008019263204047626576846962746670756146924470498203488 : Int) * 5522484205650559043956626653947697981601244894802967878538312226561165065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH3)) = q11EdgeS000G013082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 2 3 q11EdgeS000G013082P03LogH3 q11EdgeS000G013082P03LogH2 q11EdgeS000G013082P03LogH3_exact hBridge32
theorem q11EdgeS000G013082P03LogH1_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 1 5 = q11EdgeS000G013082P03LogH1 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH1 = N3.frac (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603) (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P03LogH2 = N3.frac (1115094127053007780008019263204047626576846962746670756146924470498203488) (5522484205650559043956626653947697981601244894802967878538312226561165065) := rfl
  have hInt19 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5522484205650559043956626653947697981601244894802967878538312226561165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3229984753685827142041 : Int) * (1115094127053007780008019263204047626576846962746670756146924470498203488 : Int) * (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) = (3601737029305821770479748505355205669073559808844553692387127467727633222825088581599897639008 : Int) * 242972944990785544110489 * 5522484205650559043956626653947697981601244894802967878538312226561165065 := rfl
  have hBridge23 : ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH2) = N3.frac (3601737029305821770479748505355205669073559808844553692387127467727633222825088581599897639008) (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 + (3601737029305821770479748505355205669073559808844553692387127467727633222825088581599897639008 : Int) * 3) * (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) = (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603 : Int) * 3 * 1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH2)) = N3.frac (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603) (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603 : Int) * 1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 = (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603 : Int) * 1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH2)) = q11EdgeS000G013082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 1 4 q11EdgeS000G013082P03LogH2 q11EdgeS000G013082P03LogH1 q11EdgeS000G013082P03LogH2_exact hBridge32
theorem q11EdgeS000G013082P03LogH0_exact : hsum (q11EdgeS000G013082P03LogY ^ 2) 0 6 = q11EdgeS000G013082P03LogH0 := by
  have hBridge1 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt2 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge6 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge8 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P03LogH0 = N3.frac (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588) (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P03LogH1 = N3.frac (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603) (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785) := rfl
  have hInt19 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3229984753685827142041 : Int) * (450873154066644250001492335201139295854642133399433227642256923471978964582850461181712206594603 : Int) * (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) = (1456313413481501920056478572772034512075614739314689757038224363726281104927166579122275481288086236311799328585004723 : Int) * 242972944990785544110489 * 1341814251112015284693037760087352270556705720771766021849609388012753994080076117800336926866785 := rfl
  have hBridge23 : ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH1) = N3.frac (1456313413481501920056478572772034512075614739314689757038224363726281104927166579122275481288086236311799328585004723) (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 + (1456313413481501920056478572772034512075614739314689757038224363726281104927166579122275481288086236311799328585004723 : Int) * 1) * (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) = (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588 : Int) * 1 * 326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH1)) = N3.frac (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588) (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588 : Int) * 326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 = (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588 : Int) * 326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P03LogY ^ 2) * q11EdgeS000G013082P03LogH1)) = q11EdgeS000G013082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 0 5 q11EdgeS000G013082P03LogH1 q11EdgeS000G013082P03LogH0 q11EdgeS000G013082P03LogH1_exact hBridge32
theorem q11EdgeS000G013082P03LogP0_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P03LogP0 := by
  have hBridge1 : q11EdgeS000G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P03LogP1_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P03LogP1 := by
  have hBridge1 : q11EdgeS000G013082P03LogP1 = N3.frac (3229984753685827142041) (242972944990785544110489) := rfl
  have hBridge2 : q11EdgeS000G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt4 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge8 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge10 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3229984753685827142041 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 1 * 242972944990785544110489 := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogP0 * (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3229984753685827142041 : Int) * 242972944990785544110489 = (3229984753685827142041 : Int) * 242972944990785544110489 := rfl
  have hBridge19 : (q11EdgeS000G013082P03LogP0 * (q11EdgeS000G013082P03LogY ^ 2)) = q11EdgeS000G013082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 0 q11EdgeS000G013082P03LogP0 q11EdgeS000G013082P03LogP1 q11EdgeS000G013082P03LogP0_exact hBridge19
theorem q11EdgeS000G013082P03LogP2_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P03LogP2 := by
  have hBridge1 : q11EdgeS000G013082P03LogP2 = N3.frac (10432801509042893433442349470506125989645681) (59035851997495298031990741637549743954239819121) := rfl
  have hBridge2 : q11EdgeS000G013082P03LogP1 = N3.frac (3229984753685827142041) (242972944990785544110489) := rfl
  have hBridge3 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt4 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge8 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge10 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge9.trans hBridge8
  have hInt11 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59035851997495298031990741637549743954239819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3229984753685827142041 : Int) * (3229984753685827142041 : Int) * (59035851997495298031990741637549743954239819121 : Int) = (10432801509042893433442349470506125989645681 : Int) * 242972944990785544110489 * 242972944990785544110489 := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogP1 * (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (10432801509042893433442349470506125989645681) (59035851997495298031990741637549743954239819121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59035851997495298031990741637549743954239819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59035851997495298031990741637549743954239819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10432801509042893433442349470506125989645681 : Int) * 59035851997495298031990741637549743954239819121 = (10432801509042893433442349470506125989645681 : Int) * 59035851997495298031990741637549743954239819121 := rfl
  have hBridge19 : (q11EdgeS000G013082P03LogP1 * (q11EdgeS000G013082P03LogY ^ 2)) = q11EdgeS000G013082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 1 q11EdgeS000G013082P03LogP1 q11EdgeS000G013082P03LogP2 q11EdgeS000G013082P03LogP1_exact hBridge19
theorem q11EdgeS000G013082P03LogP3_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P03LogP3 := by
  have hBridge1 : q11EdgeS000G013082P03LogP3 = N3.frac (33697789812439035855450528714971502529546151511563163158449174921) (14344114819871581932354874425838176575587649077410306178021590198860169) := rfl
  have hBridge2 : q11EdgeS000G013082P03LogP2 = N3.frac (10432801509042893433442349470506125989645681) (59035851997495298031990741637549743954239819121) := rfl
  have hBridge3 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt4 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge8 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge10 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge9.trans hBridge8
  have hInt11 : (59035851997495298031990741637549743954239819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14344114819871581932354874425838176575587649077410306178021590198860169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10432801509042893433442349470506125989645681 : Int) * (3229984753685827142041 : Int) * (14344114819871581932354874425838176575587649077410306178021590198860169 : Int) = (33697789812439035855450528714971502529546151511563163158449174921 : Int) * 59035851997495298031990741637549743954239819121 * 242972944990785544110489 := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogP2 * (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (33697789812439035855450528714971502529546151511563163158449174921) (14344114819871581932354874425838176575587649077410306178021590198860169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14344114819871581932354874425838176575587649077410306178021590198860169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14344114819871581932354874425838176575587649077410306178021590198860169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33697789812439035855450528714971502529546151511563163158449174921 : Int) * 14344114819871581932354874425838176575587649077410306178021590198860169 = (33697789812439035855450528714971502529546151511563163158449174921 : Int) * 14344114819871581932354874425838176575587649077410306178021590198860169 := rfl
  have hBridge19 : (q11EdgeS000G013082P03LogP2 * (q11EdgeS000G013082P03LogY ^ 2)) = q11EdgeS000G013082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 2 q11EdgeS000G013082P03LogP2 q11EdgeS000G013082P03LogP3 q11EdgeS000G013082P03LogP2_exact hBridge19
theorem q11EdgeS000G013082P03LogP4_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P03LogP4 := by
  have hBridge1 : q11EdgeS000G013082P03LogP4 = N3.frac (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761) (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641) := rfl
  have hBridge2 : q11EdgeS000G013082P03LogP3 = N3.frac (33697789812439035855450528714971502529546151511563163158449174921) (14344114819871581932354874425838176575587649077410306178021590198860169) := rfl
  have hBridge3 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt4 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge8 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge10 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge9.trans hBridge8
  have hInt11 : (14344114819871581932354874425838176575587649077410306178021590198860169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33697789812439035855450528714971502529546151511563163158449174921 : Int) * (3229984753685827142041 : Int) * (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 : Int) = (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761 : Int) * 14344114819871581932354874425838176575587649077410306178021590198860169 * 242972944990785544110489 := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogP3 * (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761) (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761 : Int) * 3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 = (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761 : Int) * 3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 := rfl
  have hBridge19 : (q11EdgeS000G013082P03LogP3 * (q11EdgeS000G013082P03LogY ^ 2)) = q11EdgeS000G013082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 3 q11EdgeS000G013082P03LogP3 q11EdgeS000G013082P03LogP4 q11EdgeS000G013082P03LogP3_exact hBridge19
theorem q11EdgeS000G013082P03LogP5_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P03LogP5 := by
  have hBridge1 : q11EdgeS000G013082P03LogP5 = N3.frac (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201) (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449) := rfl
  have hBridge2 : q11EdgeS000G013082P03LogP4 = N3.frac (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761) (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641) := rfl
  have hBridge3 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt4 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge8 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge10 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge9.trans hBridge8
  have hInt11 : (3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108843347327087674435288909087435797700986311260775159450227894473672959990823921953761 : Int) * (3229984753685827142041 : Int) * (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 : Int) = (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201 : Int) * 3485231821070169570631266909317798105342092781225366290518465942890270114493704202078797212641 * 242972944990785544110489 := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogP4 * (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201) (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201 : Int) * 846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 = (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201 : Int) * 846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 := rfl
  have hBridge19 : (q11EdgeS000G013082P03LogP4 * (q11EdgeS000G013082P03LogY ^ 2)) = q11EdgeS000G013082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 4 q11EdgeS000G013082P03LogP4 q11EdgeS000G013082P03LogP5 q11EdgeS000G013082P03LogP4_exact hBridge19
theorem q11EdgeS000G013082P03LogP6_exact : (q11EdgeS000G013082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P03LogP6 := by
  have hBridge1 : q11EdgeS000G013082P03LogP6 = N3.frac (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241) (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561) := rfl
  have hBridge2 : q11EdgeS000G013082P03LogP5 = N3.frac (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201) (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449) := rfl
  have hBridge3 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hInt4 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge8 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge10 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge9.trans hBridge8
  have hInt11 : (846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (351562352406624214147723517684212021556159004952358452124220244597292490331756351884917708984435743581166201 : Int) * (3229984753685827142041 : Int) * (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 : Int) = (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241 : Int) * 846817039541017637345693258295094611099701724402624072291620972563194616018856370703846335846399695879681086931491449 * 242972944990785544110489 := rfl
  have hBridge15 : (q11EdgeS000G013082P03LogP5 * (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241) (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241 : Int) * 205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 = (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241 : Int) * 205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 := rfl
  have hBridge19 : (q11EdgeS000G013082P03LogP5 * (q11EdgeS000G013082P03LogY ^ 2)) = q11EdgeS000G013082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03LogY ^ 2) 5 q11EdgeS000G013082P03LogP5 q11EdgeS000G013082P03LogP6 q11EdgeS000G013082P03LogP5_exact hBridge19
def q11EdgeS000G013082P03LogPositive : QI := ⟨((1269571530727 : Rat) / 1099511627776), ((317392882683 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082P03LogPositive_exact : logPos q11EdgeS000G013082P03LogArgument q11EdgeS000G013082P03LogK = q11EdgeS000G013082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P03LogArgument q11EdgeS000G013082P03LogK q11EdgeS000G013082P03LogDown q11EdgeS000G013082P03LogUp q11EdgeS000G013082P03LogY q11EdgeS000G013082P03LogH0 q11EdgeS000G013082P03LogP6 q11EdgeS000G013082P03LogPositive
    q11EdgeS000G013082P03LogDown_exact q11EdgeS000G013082P03LogUp_exact q11EdgeS000G013082P03LogY_exact q11EdgeS000G013082P03LogH0_exact q11EdgeS000G013082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03LogDown = N3.frac (218044952123) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G013082P03LogUp = N3.frac (872179808493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P03LogY = N3.frac (-56832954821) (492922859067) := rfl
  have hBridge7 : q11EdgeS000G013082P03LogH0 = N3.frac (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588) (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865) := rfl
  have hBridge8 : q11EdgeS000G013082P03LogP6 = N3.frac (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241) (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (218044952123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218044952122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492922859067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492922859066 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56832954821 : Int) * 1 < (0 : Int) * 492922859067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56832954820 rfl
  have hBridge16 : q11EdgeS000G013082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082P03LogY) = N3.frac (56832954821) (492922859067) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56832954821) (492922859067))
  have hInt18 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56832954821 : Int) * (327480873636773292298148383016383459785460778634324957589312298800556208272186869300103114782151969149989017797209212588 : Int) * (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) = (-18611705696140346485400094313924324872798762784792072394506126950191663474404262813802192213055420119857511621114956118898788486748 : Int) * 492922859067 * 326024560223291790378091904443611425273385163895010267832274074436829927167259702720980839300863882913677218468624207865 := rfl
  have hBridge22 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0) = N3.frac (-18611705696140346485400094313924324872798762784792072394506126950191663474404262813802192213055420119857511621114956118898788486748) (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18611705696140346485400094313924324872798762784792072394506126950191663474404262813802192213055420119857511621114956118898788486748 : Int) * (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) = (-37223411392280692970800188627848649745597525569584144789012253900383326948808525627604384426110840239715023242229912237797576973496 : Int) * 1 * 160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) = N3.frac (-37223411392280692970800188627848649745597525569584144789012253900383326948808525627604384426110840239715023242229912237797576973496) (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101420667546086468139754228433297009531934854586866725439674211794952282582132782577202965175791070348226524411707103440483779530366873471713856481372587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56832954821 : Int) * (1135541038243320071297999814885131477165307172730724907499754214646129864720768007909967093436600001760649361760211279145655356241 : Int) * (101420667546086468139754228433297009531934854586866725439674211794952282582132782577202965175791070348226524411707103440483779530366873471713856481372587 : Int) = (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * 492922859067 * 205753629965659545385488074701906467127155734705635331905750884556293164965313853550717429779195942205269884397781643934334985642786814708561 := rfl
  have hBridge32 : ((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) = N3.frac (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861) (101420667546086468139754228433297009531934854586866725439674211794952282582132782577202965175791070348226524411707103440483779530366873471713856481372587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492922859067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56832954821 : Int) * (-56832954821 : Int) * (242972944990785544110489 : Int) = (3229984753685827142041 : Int) * 492922859067 * 492922859067 := rfl
  have hBridge37 : (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) = N3.frac (3229984753685827142041) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082P03LogY ^ 2) = (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogY) := pow_two q11EdgeS000G013082P03LogY
  have hBridge39 : (q11EdgeS000G013082P03LogY ^ 2) = N3.frac (3229984753685827142041) (242972944990785544110489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242972944990785544110489 - (3229984753685827142041 : Int) * 1) * (242972944990785544110489 : Int) = (239742960237099716968448 : Int) * 1 * 242972944990785544110489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2)) = N3.frac (239742960237099716968448) (242972944990785544110489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (101420667546086468139754228433297009531934854586866725439674211794952282582132782577202965175791070348226524411707103440483779530366873471713856481372587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242972944990785544110489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (100072421921887767279004261116269872605179573824716022285848955427758990157523443869117669691384028054053167464861031452416155434078005383812813825245184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239742960237099716968448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * 242972944990785544110489 * (100072421921887767279004261116269872605179573824716022285848955427758990157523443869117669691384028054053167464861031452416155434078005383812813825245184 : Int) = (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * 101420667546086468139754228433297009531934854586866725439674211794952282582132782577202965175791070348226524411707103440483779530366873471713856481372587 * (239742960237099716968448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))) = N3.frac (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861) (100072421921887767279004261116269872605179573824716022285848955427758990157523443869117669691384028054053167464861031452416155434078005383812813825245184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100072421921887767279004261116269872605179573824716022285848955427758990157523443869117669691384028054053167464861031452416155434078005383812813825245184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * (50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 : Int) = (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * 1 * 100072421921887767279004261116269872605179573824716022285848955427758990157523443869117669691384028054053167464861031452416155434078005383812813825245184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2)))) = N3.frac (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861) (50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G013082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G013082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872179808493 : Int) * 274877906944 - (218044952123 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G013082P03LogUp - q11EdgeS000G013082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872179808492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (218044952123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (872179808492 : Int) = (1 : Int) * 1099511627776 * (218044952123 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082P03LogUp - q11EdgeS000G013082P03LogDown) / q11EdgeS000G013082P03LogDown) = N3.frac (1) (872179808492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19263941219963395201208320264881950476497067961257834290025923919843605605323262944805151415591425400405234736985748554590109921060016036383966661359697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37223411392280692970800188627848649745597525569584144789012253900383326948808525627604384426110840239715023242229912237797576973496 : Int) * 50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 - (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * 160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955) * (19263941219963395201208320264881950476497067961257834290025923919843605605323262944805151415591425400405234736985748554590109921060016036383966661359697920 : Int) = (-4462025418679223813412034507429665505392029405937958421074083443138485035252212708122013592688555423198050066116741479952258726291081665848091820136453589 : Int) * 160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 * 50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) = N3.frac (-4462025418679223813412034507429665505392029405937958421074083443138485035252212708122013592688555423198050066116741479952258726291081665848091820136453589) (19263941219963395201208320264881950476497067961257834290025923919843605605323262944805151415591425400405234736985748554590109921060016036383966661359697920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19263941219963395201208320264881950476497067961257834290025923919843605605323262944805151415591425400405234736985748554590109921060016036383966661359697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1837152597423877258416015650261111304902750774503501347544281379684792099506689352493777410086767711678050492952895026644717208963395694387814203392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4462025418679223813412034507429665505392029405937958421074083443138485035252212708122013592688555423198050066116741479952258726291081665848091820136453589 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19263941219963395201208320264881950476497067961257834290025923919843605605323262944805151415591425400405234736985748554590109921060016036383966661359697920) * (1837152597423877258416015650261111304902750774503501347544281379684792099506689352493777410086767711678050492952895026644717208963395694387814203392000000000000000000000 : Int) = (2121302382230859509895394575839880011745784643399402463218979827958827445027167433061757966763095462618085963440575571597115130013761808167699833409741387636706182431803 : Int) * 19263941219963395201208320264881950476497067961257834290025923919843605605323262944805151415591425400405234736985748554590109921060016036383966661359697920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogK : Rat) * L2.lo)) = N3.frac (2121302382230859509895394575839880011745784643399402463218979827958827445027167433061757966763095462618085963440575571597115130013761808167699833409741387636706182431803) (1837152597423877258416015650261111304902750774503501347544281379684792099506689352493777410086767711678050492952895026644717208963395694387814203392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37223411392280692970800188627848649745597525569584144789012253900383326948808525627604384426110840239715023242229912237797576973496 : Int) * 50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 + (64536152523874042817121722307033040546380895696392531866512935349587835104174249973969330456878973527911505632540572663099650339681413387861 : Int) * 160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955) * (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 : Int) = (-1487341806209843658656217164820160593071871321572415043795953731200423358344343358363933140069533012915417752166749873538400828446831645028845710609266873 : Int) * 160704958351326313239358302458431905628543837088628843035205957187743385583315028980922354674707102568808904885938219974823907961955 * 50036210960943883639502130558134936302589786912358011142924477713879495078761721934558834845692014027026583732430515726208077717039002691906406912622592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) = N3.frac (-1487341806209843658656217164820160593071871321572415043795953731200423358344343358363933140069533012915417752166749873538400828446831645028845710609266873) (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872179808492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1487341806209843658656217164820160593071871321572415043795953731200423358344343358363933140069533012915417752166749873538400828446831645028845710609266873 : Int) * 872179808492 + (1 : Int) * 6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640) * (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 : Int) = (-1487341806202481284891694619821896105294964212941827800015708262034359070741722195983979476786990573222157168445022387286041582952769536996253596078880953 : Int) * 6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 * 872179808492 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogUp - q11EdgeS000G013082P03LogDown) / q11EdgeS000G013082P03LogDown)) = N3.frac (-1487341806202481284891694619821896105294964212941827800015708262034359070741722195983979476786990573222157168445022387286041582952769536996253596078880953) (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (612384199141292419472005216753703768300916924834500449181427126561597366502229784164592470028922570559350164317631675548239069654465231462604734464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1487341806202481284891694619821896105294964212941827800015708262034359070741722195983979476786990573222157168445022387286041582952769536996253596078880953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640) * (612384199141292419472005216753703768300916924834500449181427126561597366502229784164592470028922570559350164317631675548239069654465231462604734464000000000000000000000 : Int) = (707100794079234993402360635056898886740145117124365402689075556239302252501652054815655441001384293477484701017364084705515238208765906320605324329263706680877563248279 : Int) * 6421313739987798400402773421627316825499022653752611430008641306614535201774420981601717138530475133468411578995249518196703307020005345461322220453232640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogUp - q11EdgeS000G013082P03LogDown) / q11EdgeS000G013082P03LogDown)) + ((q11EdgeS000G013082P03LogK : Rat) * L2.hi)) = N3.frac (707100794079234993402360635056898886740145117124365402689075556239302252501652054815655441001384293477484701017364084705515238208765906320605324329263706680877563248279) (612384199141292419472005216753703768300916924834500449181427126561597366502229784164592470028922570559350164317631675548239069654465231462604734464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1837152597423877258416015650261111304902750774503501347544281379684792099506689352493777410086767711678050492952895026644717208963395694387814203392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269571530727 : Int) * 1837152597423877258416015650261111304902750774503501347544281379684792099506689352493777410086767711678050492952895026644717208963395694387814203392000000000000000000000 ≤ (2121302382230859509895394575839880011745784643399402463218979827958827445027167433061757966763095462618085963440575571597115130013761808167699833409741387636706182431803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243030118069737093120197445623952111025687216743945755493813056660318046631560305555904264909898134640606889606610895411722343870334442055225869647816372634530640560128 rfl
  have hInt115 : (2121302382230859509895394575839880011745784643399402463218979827958827445027167433061757966763095462618085963440575571597115130013761808167699833409741387636706182431803 : Int) * 1099511627776 < ((1269571530727 : Int)+1) * 1837152597423877258416015650261111304902750774503501347544281379684792099506689352493777410086767711678050492952895026644717208963395694387814203392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594122479354140165295818204637159193877063557759555592050468323024474052875129046937873145176869577037443603346284131232994865093061252332588333744183627365469359439871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogK : Rat) * L2.lo))) = N3.frac (1269571530727) 1099511627776 := root129_rdn_cert (1269571530727 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (612384199141292419472005216753703768300916924834500449181427126561597366502229784164592470028922570559350164317631675548239069654465231462604734464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269571530732 : Int)-1) * 612384199141292419472005216753703768300916924834500449181427126561597366502229784164592470028922570559350164317631675548239069654465231462604734464000000000000000000000 < (707100794079234993402360635056898886740145117124365402689075556239302252501652054815655441001384293477484701017364084705515238208765906320605324329263706680877563248279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473697977889948536378845602781164762867172034711679449393815283820528512995087318367708243039360224366645596971185874933837013503372365052882711067095739271637320597503 rfl
  have hInt119 : (707100794079234993402360635056898886740145117124365402689075556239302252501652054815655441001384293477484701017364084705515238208765906320605324329263706680877563248279 : Int) * 1099511627776 ≤ (1269571530732 : Int) * 612384199141292419472005216753703768300916924834500449181427126561597366502229784164592470028922570559350164317631675548239069654465231462604734464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138686221251343883093159613972539005433744890122820999787611842741068853507142465796884226989562346192704567346445800614402056151092866409722023396904260728362679402496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogUp - q11EdgeS000G013082P03LogDown) / q11EdgeS000G013082P03LogDown)) + ((q11EdgeS000G013082P03LogK : Rat) * L2.hi))) = N3.frac (1269571530732) 1099511627776 := root129_rup_cert (1269571530732 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082P03LogPositive.lo = N3.frac (1269571530727) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G013082P03LogPositive.hi = N3.frac (317392882683) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269571530727 : Int) * 1099511627776 = (1269571530727 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogK : Rat) * L2.lo))) = q11EdgeS000G013082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269571530732 : Int) * 274877906944 = (317392882683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082P03LogY * q11EdgeS000G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P03LogY) * q11EdgeS000G013082P03LogP6) / ((1 : Rat) - (q11EdgeS000G013082P03LogY ^ 2))))) + ((q11EdgeS000G013082P03LogUp - q11EdgeS000G013082P03LogDown) / q11EdgeS000G013082P03LogDown)) + ((q11EdgeS000G013082P03LogK : Rat) * L2.hi))) = q11EdgeS000G013082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082P03LogValue : QI := ⟨((1269571530727 : Rat) / 1099511627776), ((317392882683 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082P03LogValue_exact : logI q11EdgeS000G013082P03LogArgument = q11EdgeS000G013082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P03LogArgument q11EdgeS000G013082P03LogK q11EdgeS000G013082P03LogPositive q11EdgeS000G013082P03LogValue q11EdgeS000G013082P03LogK_exact q11EdgeS000G013082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03LogArgument = N3.frac (30992696404806694923476692673356283121) (9767719265402352951976003385251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9767719265402352951976003385251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9767719265402352951976003385251562499 rfl
  have hInt7 : (0 : Int) * 9767719265402352951976003385251562500 < (30992696404806694923476692673356283121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30992696404806694923476692673356283120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P03LogPositive.lo = N3.frac (1269571530727) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082P03LogPositive.hi = N3.frac (317392882683) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G013082P03LogValue.lo = N3.frac (1269571530727) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082P03LogValue.hi = N3.frac (317392882683) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269571530727 : Int) * 1099511627776 = (1269571530727 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082P03LogPositive.lo = q11EdgeS000G013082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317392882683 : Int) * 274877906944 = (317392882683 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G013082P03LogPositive.hi = q11EdgeS000G013082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P03AtanMagnitude : Rat := ((1855538419332822413 : Rat) / 24700369375000000)
def q11EdgeS000G013082P03AtanReduced : Rat := ((24700369375000000 : Rat) / 1855538419332822413)
def q11EdgeS000G013082P03AtanRatio : Rat := ((24700369375000000 : Rat) / 1855538419332822413)
def q11EdgeS000G013082P03AtanDown : Rat := ((1829546013 : Rat) / 137438953472)
def q11EdgeS000G013082P03AtanUp : Rat := ((14636368105 : Rat) / 1099511627776)
def q11EdgeS000G013082P03AtanIndex : Nat := 0
theorem q11EdgeS000G013082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P03AtanArgument = q11EdgeS000G013082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P03AtanArgument = N3.frac (1855538419332822413) (24700369375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24700369375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24700369374999999 rfl
  have hInt5 : (0 : Int) * 24700369375000000 ≤ (1855538419332822413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855538419332822413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P03AtanMagnitude = N3.frac (1855538419332822413) (24700369375000000) := rfl
  have hInt8 : (24700369375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24700369375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1855538419332822413 : Int) * 24700369375000000 = (1855538419332822413 : Int) * 24700369375000000 := rfl
  have hBridge11 : q11EdgeS000G013082P03AtanArgument = q11EdgeS000G013082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P03AtanMagnitude = q11EdgeS000G013082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P03AtanMagnitude = N3.frac (1855538419332822413) (24700369375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24700369375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24700369374999999 rfl
  have hInt5 : (1 : Int) * 24700369375000000 < (1855538419332822413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1830838049957822412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24700369375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24700369375000000 * (1855538419332822413 : Int) = (24700369375000000 : Int) * 1 * (1855538419332822413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P03AtanMagnitude) = N3.frac (24700369375000000) (1855538419332822413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P03AtanReduced = N3.frac (24700369375000000) (1855538419332822413) := rfl
  have hInt14 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24700369375000000 : Int) * 1855538419332822413 = (24700369375000000 : Int) * 1855538419332822413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P03AtanMagnitude) = q11EdgeS000G013082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P03AtanIndex_exact : atIdx q11EdgeS000G013082P03AtanReduced = q11EdgeS000G013082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P03AtanReduced = N3.frac (24700369375000000) (1855538419332822413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1855538419332822413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855538419332822412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24700369375000000 : Int) * 8 < (1 : Int) * 1855538419332822413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657935464332822412 rfl
  have hBridge13 : q11EdgeS000G013082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P03AtanIndex]
theorem q11EdgeS000G013082P03AtanRatio_exact : (q11EdgeS000G013082P03AtanReduced - (q11EdgeS000G013082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P03AtanReduced * ((q11EdgeS000G013082P03AtanIndex : Rat) / 4)) = q11EdgeS000G013082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P03AtanReduced = N3.frac (24700369375000000) (1855538419332822413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24700369375000000 : Int) * 1 - (0 : Int) * 1855538419332822413) * (1855538419332822413 : Int) = (24700369375000000 : Int) * 1855538419332822413 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P03AtanReduced - ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (24700369375000000) (1855538419332822413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24700369375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1855538419332822413 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P03AtanReduced * ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P03AtanReduced * ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24700369375000000 : Int) * 1 * (1855538419332822413 : Int) = (24700369375000000 : Int) * 1855538419332822413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P03AtanReduced - ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P03AtanReduced * ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24700369375000000) (1855538419332822413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P03AtanRatio = N3.frac (24700369375000000) (1855538419332822413) := rfl
  have hInt35 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1855538419332822413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24700369375000000 : Int) * 1855538419332822413 = (24700369375000000 : Int) * 1855538419332822413 := rfl
  have hBridge38 : ((q11EdgeS000G013082P03AtanReduced - ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P03AtanReduced * ((q11EdgeS000G013082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P03AtanDown_exact : rdn q11EdgeS000G013082P03AtanRatio = q11EdgeS000G013082P03AtanDown := by
  have hBridge1 : q11EdgeS000G013082P03AtanRatio = N3.frac (24700369375000000) (1855538419332822413) := rfl
  have hInt2 : 0 < (1855538419332822413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14636368104 : Int) * 1855538419332822413 ≤ (24700369375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705210834070485048 rfl
  have hInt4 : (24700369375000000 : Int) * 1099511627776 < ((14636368104 : Int)+1) * 1855538419332822413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150327585262337364 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P03AtanRatio) = N3.frac (14636368104) 1099511627776 := root129_rdn_cert (14636368104 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14636368104 : Int) * 137438953472 = (1829546013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P03AtanRatio) = q11EdgeS000G013082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P03AtanUp_exact : rup q11EdgeS000G013082P03AtanRatio = q11EdgeS000G013082P03AtanUp := by
  have hBridge1 : q11EdgeS000G013082P03AtanRatio = N3.frac (24700369375000000) (1855538419332822413) := rfl
  have hInt2 : 0 < (1855538419332822413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14636368105 : Int)-1) * 1855538419332822413 < (24700369375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705210834070485047 rfl
  have hInt4 : (24700369375000000 : Int) * 1099511627776 ≤ (14636368105 : Int) * 1855538419332822413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150327585262337365 rfl
  have hBridge5 : (rup q11EdgeS000G013082P03AtanRatio) = N3.frac (14636368105) 1099511627776 := root129_rup_cert (14636368105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P03AtanUp = N3.frac (14636368105) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14636368105 : Int) * 1099511627776 = (14636368105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P03AtanRatio) = q11EdgeS000G013082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P03AtanH0 : Rat := ((925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G013082P03AtanH1 : Rat := ((49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G013082P03AtanH2 : Rat := ((518913293989138198303565143365498677442208250011124723544368926982933 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G013082P03AtanH3 : Rat := ((3924390286554840228612580848301415391130774455 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G013082P03AtanH4 : Rat := ((207754000098741231637103 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G013082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P03AtanP1 : Rat := ((3347238613684196169 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G013082P03AtanP2 : Rat := ((11204006336938499440955071591674276561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G013082P03AtanP3 : Rat := ((37502482638962971748228773735941609507964322211882694809 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G013082P03AtanP4 : Rat := ((125529757998158052262466941209577380784125177167030487737231205982713986721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G013082P03AtanP5 : Rat := ((420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G013082P03AtanP6 : Rat := ((1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G013082P03AtanH6_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 6 0 = q11EdgeS000G013082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P03AtanH5_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 5 1 = q11EdgeS000G013082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3347238613684196169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH6)) = q11EdgeS000G013082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P03AtanDown ^ 2) 5 0 q11EdgeS000G013082P03AtanH6 q11EdgeS000G013082P03AtanH5 q11EdgeS000G013082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bd093de097cf68de : q11EdgeS000G013082P03AtanH4 = N3.frac (207754000098741231637103) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanH4_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 4 2 = q11EdgeS000G013082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH4 = N3.frac (207754000098741231637103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bd093de097cf68de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3347238613684196169 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-3347238613684196169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH5) = N3.frac (-3347238613684196169) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-3347238613684196169 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207754000098741231637103 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH5)) = N3.frac (207754000098741231637103) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207754000098741231637103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207754000098741231637103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH5)) = q11EdgeS000G013082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P03AtanDown ^ 2) 4 1 q11EdgeS000G013082P03AtanH5 q11EdgeS000G013082P03AtanH4 q11EdgeS000G013082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26fe259a842270d3 : q11EdgeS000G013082P03AtanH3 = N3.frac (3924390286554840228612580848301415391130774455) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanH3_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 3 3 = q11EdgeS000G013082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH3 = N3.frac (3924390286554840228612580848301415391130774455) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_26fe259a842270d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P03AtanH4 = N3.frac (207754000098741231637103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bd093de097cf68de
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3347238613684196169 : Int) * (207754000098741231637103 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-77266912364206328243652526385176274539823 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH4) = N3.frac (-77266912364206328243652526385176274539823) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-77266912364206328243652526385176274539823 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924390286554840228612580848301415391130774455 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH4)) = N3.frac (3924390286554840228612580848301415391130774455) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924390286554840228612580848301415391130774455 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924390286554840228612580848301415391130774455 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH4)) = q11EdgeS000G013082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P03AtanDown ^ 2) 3 2 q11EdgeS000G013082P03AtanH4 q11EdgeS000G013082P03AtanH3 q11EdgeS000G013082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4546c8913ff1790c : q11EdgeS000G013082P03AtanH2 = N3.frac (518913293989138198303565143365498677442208250011124723544368926982933) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanH2_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 2 4 = q11EdgeS000G013082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH2 = N3.frac (518913293989138198303565143365498677442208250011124723544368926982933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4546c8913ff1790c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P03AtanH3 = N3.frac (3924390286554840228612580848301415391130774455) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_26fe259a842270d3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3347238613684196169 : Int) * (3924390286554840228612580848301415391130774455 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-13135870702323548754979411925842605061356024556259343375114062895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH3) = N3.frac (-13135870702323548754979411925842605061356024556259343375114062895) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-13135870702323548754979411925842605061356024556259343375114062895 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518913293989138198303565143365498677442208250011124723544368926982933 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH3)) = N3.frac (518913293989138198303565143365498677442208250011124723544368926982933) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518913293989138198303565143365498677442208250011124723544368926982933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518913293989138198303565143365498677442208250011124723544368926982933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH3)) = q11EdgeS000G013082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P03AtanDown ^ 2) 2 3 q11EdgeS000G013082P03AtanH3 q11EdgeS000G013082P03AtanH2 q11EdgeS000G013082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98a1d9f85ffe1778 : q11EdgeS000G013082P03AtanH1 = N3.frac (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanH1_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 1 5 = q11EdgeS000G013082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH1 = N3.frac (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98a1d9f85ffe1778
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P03AtanH2 = N3.frac (518913293989138198303565143365498677442208250011124723544368926982933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4546c8913ff1790c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3347238613684196169 : Int) * (518913293989138198303565143365498677442208250011124723544368926982933 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-1736926614794502667745483426324739515267601492304919957764467634344892250956292486983677 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH2) = N3.frac (-1736926614794502667745483426324739515267601492304919957764467634344892250956292486983677) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-1736926614794502667745483426324739515267601492304919957764467634344892250956292486983677 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH2)) = N3.frac (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH2)) = q11EdgeS000G013082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P03AtanDown ^ 2) 1 4 q11EdgeS000G013082P03AtanH2 q11EdgeS000G013082P03AtanH1 q11EdgeS000G013082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cde80154d3b7a342 : q11EdgeS000G013082P03AtanH0 = N3.frac (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanH0_exact : hsum (-q11EdgeS000G013082P03AtanDown ^ 2) 0 6 = q11EdgeS000G013082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge8 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (-3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P03AtanH0 = N3.frac (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cde80154d3b7a342
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P03AtanH1 = N3.frac (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98a1d9f85ffe1778
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3347238613684196169 : Int) * (49010967400704187942831237927071687781755155418109676271058836159686765348802420615077048329 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-54683800859218139135866483141608518455133707765317951105496074838344278744879410894101890353219422594509883867 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH1) = N3.frac (-54683800859218139135866483141608518455133707765317951105496074838344278744879410894101890353219422594509883867) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-54683800859218139135866483141608518455133707765317951105496074838344278744879410894101890353219422594509883867 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH1)) = N3.frac (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P03AtanDown ^ 2)) * q11EdgeS000G013082P03AtanH1)) = q11EdgeS000G013082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P03AtanDown ^ 2) 0 5 q11EdgeS000G013082P03AtanH1 q11EdgeS000G013082P03AtanH0 q11EdgeS000G013082P03AtanH1_exact hBridge33
theorem q11EdgeS000G013082P03AtanP0_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e30f3a49160e684f : q11EdgeS000G013082P03AtanP1 = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanP1_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP1 = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e30f3a49160e684f
  have hBridge2 : q11EdgeS000G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge10 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3347238613684196169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03AtanP0 * (q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3347238613684196169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (3347238613684196169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P03AtanP0 * (q11EdgeS000G013082P03AtanDown ^ 2)) = q11EdgeS000G013082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03AtanDown ^ 2) 0 q11EdgeS000G013082P03AtanP0 q11EdgeS000G013082P03AtanP1 q11EdgeS000G013082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5db955b8a69d325 : q11EdgeS000G013082P03AtanP2 = N3.frac (11204006336938499440955071591674276561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanP2_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP2 = N3.frac (11204006336938499440955071591674276561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b5db955b8a69d325
  have hBridge2 : q11EdgeS000G013082P03AtanP1 = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e30f3a49160e684f
  have hBridge3 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge10 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3347238613684196169 : Int) * (3347238613684196169 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (11204006336938499440955071591674276561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03AtanP1 * (q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (11204006336938499440955071591674276561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11204006336938499440955071591674276561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (11204006336938499440955071591674276561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P03AtanP1 * (q11EdgeS000G013082P03AtanDown ^ 2)) = q11EdgeS000G013082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03AtanDown ^ 2) 1 q11EdgeS000G013082P03AtanP1 q11EdgeS000G013082P03AtanP2 q11EdgeS000G013082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f7c9892059894f5 : q11EdgeS000G013082P03AtanP3 = N3.frac (37502482638962971748228773735941609507964322211882694809) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanP3_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP3 = N3.frac (37502482638962971748228773735941609507964322211882694809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7f7c9892059894f5
  have hBridge2 : q11EdgeS000G013082P03AtanP2 = N3.frac (11204006336938499440955071591674276561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b5db955b8a69d325
  have hBridge3 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge10 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11204006336938499440955071591674276561 : Int) * (3347238613684196169 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (37502482638962971748228773735941609507964322211882694809 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03AtanP2 * (q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (37502482638962971748228773735941609507964322211882694809) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37502482638962971748228773735941609507964322211882694809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (37502482638962971748228773735941609507964322211882694809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P03AtanP2 * (q11EdgeS000G013082P03AtanDown ^ 2)) = q11EdgeS000G013082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03AtanDown ^ 2) 2 q11EdgeS000G013082P03AtanP2 q11EdgeS000G013082P03AtanP3 q11EdgeS000G013082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b319f106a0f2aaf6 : q11EdgeS000G013082P03AtanP4 = N3.frac (125529757998158052262466941209577380784125177167030487737231205982713986721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanP4_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP4 = N3.frac (125529757998158052262466941209577380784125177167030487737231205982713986721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b319f106a0f2aaf6
  have hBridge2 : q11EdgeS000G013082P03AtanP3 = N3.frac (37502482638962971748228773735941609507964322211882694809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7f7c9892059894f5
  have hBridge3 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge10 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37502482638962971748228773735941609507964322211882694809 : Int) * (3347238613684196169 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (125529757998158052262466941209577380784125177167030487737231205982713986721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03AtanP3 * (q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (125529757998158052262466941209577380784125177167030487737231205982713986721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125529757998158052262466941209577380784125177167030487737231205982713986721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (125529757998158052262466941209577380784125177167030487737231205982713986721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P03AtanP3 * (q11EdgeS000G013082P03AtanDown ^ 2)) = q11EdgeS000G013082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03AtanDown ^ 2) 3 q11EdgeS000G013082P03AtanP3 q11EdgeS000G013082P03AtanP4 q11EdgeS000G013082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72ac601dfbb9c1fa : q11EdgeS000G013082P03AtanP5 = N3.frac (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanP5_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP5 = N3.frac (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_72ac601dfbb9c1fa
  have hBridge2 : q11EdgeS000G013082P03AtanP4 = N3.frac (125529757998158052262466941209577380784125177167030487737231205982713986721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b319f106a0f2aaf6
  have hBridge3 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge10 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125529757998158052262466941209577380784125177167030487737231205982713986721 : Int) * (3347238613684196169 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03AtanP4 * (q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P03AtanP4 * (q11EdgeS000G013082P03AtanDown ^ 2)) = q11EdgeS000G013082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03AtanDown ^ 2) 4 q11EdgeS000G013082P03AtanP4 q11EdgeS000G013082P03AtanP5 q11EdgeS000G013082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df2c4065abc83782 : q11EdgeS000G013082P03AtanP6 = N3.frac (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanP6_exact : (q11EdgeS000G013082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P03AtanP6 = N3.frac (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_df2c4065abc83782
  have hBridge2 : q11EdgeS000G013082P03AtanP5 = N3.frac (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_72ac601dfbb9c1fa
  have hBridge3 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1829546013 : Int) * (1829546013 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3347238613684196169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P03AtanDown ^ 2) = (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanDown) := pow_two q11EdgeS000G013082P03AtanDown
  have hBridge10 : (q11EdgeS000G013082P03AtanDown ^ 2) = N3.frac (3347238613684196169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420178053137867194927638204667179998036769080480503061336411823189911936688323247910225071849 : Int) * (3347238613684196169 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P03AtanP5 * (q11EdgeS000G013082P03AtanDown ^ 2)) = N3.frac (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P03AtanP5 * (q11EdgeS000G013082P03AtanDown ^ 2)) = q11EdgeS000G013082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P03AtanDown ^ 2) 5 q11EdgeS000G013082P03AtanP5 q11EdgeS000G013082P03AtanP6 q11EdgeS000G013082P03AtanP5_exact hBridge19
def q11EdgeS000G013082P03AtanSeries : QI := ⟨((415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Rat) / (5005 * 2 ^ 481)), ((415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G013082P03AtanShifted : QI := ⟨((415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Rat) / (5005 * 2 ^ 481)), ((415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G013082P03AtanPositive : QI := ⟨((928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071 : Rat) / (95462799072265625 * 2 ^ 481)), ((928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G013082P03AtanValue : QI := ⟨((1712473322509 : Rat) / 1099511627776), ((1712473322511 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f6cc45f3a040f9cd : q11EdgeS000G013082P03AtanSeries.lo = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0924ce52e1c5277e : q11EdgeS000G013082P03AtanSeries.hi = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanSeries_exact : atser q11EdgeS000G013082P03AtanRatio = q11EdgeS000G013082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P03AtanRatio q11EdgeS000G013082P03AtanDown q11EdgeS000G013082P03AtanUp q11EdgeS000G013082P03AtanH0 q11EdgeS000G013082P03AtanP6 q11EdgeS000G013082P03AtanSeries
    q11EdgeS000G013082P03AtanDown_exact q11EdgeS000G013082P03AtanUp_exact q11EdgeS000G013082P03AtanH0_exact q11EdgeS000G013082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03AtanDown = N3.frac (1829546013) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G013082P03AtanUp = N3.frac (14636368105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P03AtanH0 = N3.frac (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cde80154d3b7a342
  have hBridge7 : q11EdgeS000G013082P03AtanP6 = N3.frac (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_df2c4065abc83782
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1829546013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1829546013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1829546013 : Int) * (925834744031896793624012963995086621154133954373850707876536896542019741782438353340234591232857994060715535054373 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (1693857264640432323602296739337523279322187234692602474052745775315845705545349602771911428874760097628959787085889860364849 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanH0) = N3.frac (1693857264640432323602296739337523279322187234692602474052745775315845705545349602771911428874760097628959787085889860364849) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1829546013 : Int) * (1406436204085719101582595503156247995101260134639029366572357911210147056185610028160198231267485355523835546481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) = N3.frac (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) / (13 : Rat)) = N3.frac (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1693857264640432323602296739337523279322187234692602474052745775315845705545349602771911428874760097628959787085889860364849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanH0) - ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) / (13 : Rat))) = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1693857264640432323602296739337523279322187234692602474052745775315845705545349602771911428874760097628959787085889860364849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2573139749723881692538379592991242435476754010604679371802372892463532551788069814993308399305079768734520850531989730253 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (415948768211768284992076940120574155255748693399566150681734971057798900953215881364557588516282526252778359114877463467545335770882843690898286413 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanH0) + ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) / (13 : Rat))) = N3.frac (415948768211768284992076940120574155255748693399566150681734971057798900953215881364557588516282526252778359114877463467545335770882843690898286413) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14636368105 : Int) * 137438953472 - (1829546013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G013082P03AtanUp - q11EdgeS000G013082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((415948768211768284992076940120574155255748693399566150681734971057798900953215881364557588516282526252778359114877463467545335770882843690898286413 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanH0) + ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P03AtanUp - q11EdgeS000G013082P03AtanDown)) = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P03AtanSeries.lo = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f6cc45f3a040f9cd
  have hBridge52 : q11EdgeS000G013082P03AtanSeries.hi = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0924ce52e1c5277e
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanH0) - ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) / (13 : Rat))) = q11EdgeS000G013082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanH0) + ((q11EdgeS000G013082P03AtanDown * q11EdgeS000G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P03AtanUp - q11EdgeS000G013082P03AtanDown)) = q11EdgeS000G013082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_739f3589d9435346 : q11EdgeS000G013082P03AtanShifted.lo = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3856a16b907d19ce : q11EdgeS000G013082P03AtanShifted.hi = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanShifted_exact : atanS q11EdgeS000G013082P03AtanReduced = q11EdgeS000G013082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P03AtanReduced q11EdgeS000G013082P03AtanRatio q11EdgeS000G013082P03AtanIndex q11EdgeS000G013082P03AtanSeries q11EdgeS000G013082P03AtanShifted
    q11EdgeS000G013082P03AtanIndex_exact q11EdgeS000G013082P03AtanRatio_exact q11EdgeS000G013082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03AtanSeries.lo = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f6cc45f3a040f9cd
  have hBridge5 : q11EdgeS000G013082P03AtanSeries.hi = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0924ce52e1c5277e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P03AtanSeries.lo) = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P03AtanSeries.hi) = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P03AtanShifted.lo = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_739f3589d9435346
  have hBridge17 : q11EdgeS000G013082P03AtanShifted.hi = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3856a16b907d19ce
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P03AtanSeries.lo) = q11EdgeS000G013082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P03AtanSeries.hi) = q11EdgeS000G013082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b9023a9695e5c5a5 : q11EdgeS000G013082P03AtanPositive.lo = N3.frac (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_529c918755045a02 : q11EdgeS000G013082P03AtanPositive.hi = N3.frac (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P03AtanPositive_exact : atanP q11EdgeS000G013082P03AtanMagnitude = q11EdgeS000G013082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P03AtanMagnitude q11EdgeS000G013082P03AtanReduced q11EdgeS000G013082P03AtanShifted q11EdgeS000G013082P03AtanPositive
    q11EdgeS000G013082P03AtanReduced_exact q11EdgeS000G013082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03AtanMagnitude = N3.frac (1855538419332822413) (24700369375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24700369375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24700369374999999 rfl
  have hInt7 : (1 : Int) * 24700369375000000 < (1855538419332822413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1830838049957822412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P03AtanShifted.lo = N3.frac (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_739f3589d9435346
  have hBridge24 : q11EdgeS000G013082P03AtanShifted.hi = N3.frac (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3856a16b907d19ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (415948768240188814797541881426819199462619495699878455449235181149274357569615097278679124502591793509203254783874466753790353118987067762392164173 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P03AtanShifted.hi) = N3.frac (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (415948768211768284992074958802966867866845438847279547425059653957210735350099593537430391596217649439020814267409998556123410189827934058805991603 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P03AtanShifted.lo) = N3.frac (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P03AtanPositive.lo = N3.frac (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b9023a9695e5c5a5
  have hBridge46 : q11EdgeS000G013082P03AtanPositive.hi = N3.frac (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_529c918755045a02
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P03AtanShifted.hi) = q11EdgeS000G013082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P03AtanShifted.lo) = q11EdgeS000G013082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P03AtanValue_exact : atanI q11EdgeS000G013082P03AtanArgument = q11EdgeS000G013082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P03AtanArgument q11EdgeS000G013082P03AtanMagnitude q11EdgeS000G013082P03AtanPositive q11EdgeS000G013082P03AtanValue
    q11EdgeS000G013082P03AtanMagnitude_exact q11EdgeS000G013082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03AtanArgument = N3.frac (1855538419332822413) (24700369375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24700369375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24700369374999999 rfl
  have hInt7 : (0 : Int) * 24700369375000000 ≤ (1855538419332822413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855538419332822413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P03AtanPositive.lo = N3.frac (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b9023a9695e5c5a5
  have hBridge10 : q11EdgeS000G013082P03AtanPositive.hi = N3.frac (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_529c918755045a02
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1712473322509 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 542686531332074493981702555570856849284232585309001388928911699710422301494386038526888297515974307084896946559310265618696384190815170363198868599329765873156096 rfl
  have hInt13 : (928295118397836471072419644920706951514001280430989672612658799394867571926175681700291584151895383299935484018761211725980162351709495964815611146884980979484071 : Int) * 1099511627776 < ((1712473322509 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53335177893829631921041513914418318572812920368724617008667668229526183032932035840716226937485520935387087798242840597418313009000116958196331400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P03AtanPositive.lo) = N3.frac (1712473322509) 1099511627776 := root129_rdn_cert (1712473322509 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1712473322511 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 542686534608780043727568147076192116717028882607291623099346280692262253450970521481046492351380296422687897606530977191988673718657846619441347045711621990121471 rfl
  have hInt17 : (928295118398378549662082395881384436842225901215820660192517443198129241625272672468161506569236680704362130460693741964212131819478842872994004391680749310622297 : Int) * 1099511627776 ≤ (1712473322511 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53335174617124082175175922409083051140016623070434382838233087247686231076347552886558032102079531597596136751022129024126023481157440701953852954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G013082P03AtanPositive.hi) = N3.frac (1712473322511) 1099511627776 := root129_rup_cert (1712473322511 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P03AtanValue.lo = N3.frac (1712473322509) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082P03AtanValue.hi = N3.frac (1712473322511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712473322509 : Int) * 1099511627776 = (1712473322509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P03AtanPositive.lo) = q11EdgeS000G013082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712473322511 : Int) * 1099511627776 = (1712473322511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P03AtanPositive.hi) = q11EdgeS000G013082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P03 : EV := ⟨⟨((-787132852923 : Rat) / 1099511627776), ((-787132852917 : Rat) / 1099511627776)⟩, ⟨((1269571530727 : Rat) / 2199023255552), ((317392882683 : Rat) / 549755813888)⟩, ⟨((1712473322509 : Rat) / 1099511627776), ((1712473322511 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082P03AtU_exact : edge q11EdgeS000G013082P03U q11EdgeS000G013082Y = q11EdgeS000G013082P03 := by
  refine q11Edge082_exact q11EdgeS000G013082P03U q11EdgeS000G013082Y q11EdgeS000G013082P03LogArgument q11EdgeS000G013082P03AtanArgument q11EdgeS000G013082P03LogValue q11EdgeS000G013082P03AtanValue q11EdgeS000G013082P03
    q11EdgeS000G013082P03LogArgument_exact q11EdgeS000G013082P03AtanArgument_exact q11EdgeS000G013082P03LogValue_exact q11EdgeS000G013082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P03U = N3.frac (5566615257998467239) (3125335064501461250) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (3125335064501461250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125335064501461249 rfl
  have hInt18 : (0 : Int) * 3125335064501461250 ≤ (5566615257998467239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5566615257998467239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P03LogValue.lo = N3.frac (1269571530727) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082P03LogValue.hi = N3.frac (317392882683) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269571530727 : Int) * (2199023255552 : Int) = (1269571530727 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) = N3.frac (1269571530727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317392882683 : Int) * (549755813888 : Int) = (317392882683 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) = N3.frac (317392882683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P03AtanValue.lo = N3.frac (1712473322509) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082P03AtanValue.hi = N3.frac (1712473322511) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269571530727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929451724825 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929451724825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274907379529232929033447014400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5566615257998467239 : Int) * (-929451724825 : Int) * (274907379529232929033447014400 : Int) = (-206956006119353510099792220327 : Int) * 3125335064501461250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) - (1 : Rat))) = N3.frac (-206956006119353510099792220327) (274907379529232929033447014400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1712473322509 : Int) * (85908556102885290322952192 : Int) = (3172404270810435132140625 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.lo) = N3.frac (3172404270810435132140625) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274907379529232929033447014400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274907379529232929033447014400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-206956006119353510099792220327 : Int) * 85908556102885290322952192 + (3172404270810435132140625 : Int) * 274907379529232929033447014400) * (274907379529232929033447014400 : Int) = (-196804312452760117676942220327 : Int) * 274907379529232929033447014400 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.lo)) = N3.frac (-196804312452760117676942220327) (274907379529232929033447014400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317392882683 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232362931205 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232362931205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3125335064501461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343634224411541161291808768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5566615257998467239 : Int) * (-232362931205 : Int) * (343634224411541161291808768000 : Int) = (-258695007647800233810240658599 : Int) * 3125335064501461250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) - (1 : Rat))) = N3.frac (-258695007647800233810240658599) (343634224411541161291808768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1712473322511 : Int) * (85908556102885290322952192 : Int) = (3172404270814140187546875 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.hi) = N3.frac (3172404270814140187546875) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343634224411541161291808768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343634224411541161291808768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258695007647800233810240658599 : Int) * 85908556102885290322952192 + (3172404270814140187546875 : Int) * 343634224411541161291808768000) * (343634224411541161291808768000 : Int) = (-246005390564543673060053158599 : Int) * 343634224411541161291808768000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.hi)) = N3.frac (-246005390564543673060053158599) (343634224411541161291808768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274907379529232929033447014400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-787132852923 : Int) * 274907379529232929033447014400 ≤ (-196804312452760117676942220327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160260016864692959389258088448 rfl
  have hInt80 : (-196804312452760117676942220327 : Int) * 1099511627776 < ((-787132852923 : Int)+1) * 274907379529232929033447014400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114647362664539969644188925951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.lo))) = N3.frac (-787132852923) 1099511627776 := root129_rdn_cert (-787132852923 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343634224411541161291808768000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-787132852917 : Int)-1) * 343634224411541161291808768000 < (-246005390564543673060053158599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28588455907218448050003378175 rfl
  have hInt84 : (-246005390564543673060053158599 : Int) * 1099511627776 ≤ (-787132852917 : Int) * 343634224411541161291808768000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315045768504322713241805389824 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.hi))) = N3.frac (-787132852917) 1099511627776 := root129_rup_cert (-787132852917 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P03.g.lo = N3.frac (-787132852923) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-787132852923 : Int) * 1099511627776 = (-787132852923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.lo))) = q11EdgeS000G013082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P03.g.hi = N3.frac (-787132852917) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-787132852917 : Int) * 1099511627776 = (-787132852917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P03AtanValue.hi))) = q11EdgeS000G013082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P03.l.lo = N3.frac (1269571530727) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269571530727 : Int) * 2199023255552 = (1269571530727 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.lo) = q11EdgeS000G013082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P03.l.hi = N3.frac (317392882683) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317392882683 : Int) * 549755813888 = (317392882683 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P03LogValue.hi) = q11EdgeS000G013082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P03.a.lo = N3.frac (1712473322509) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712473322509 : Int) * 1099511627776 = (1712473322509 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082P03AtanValue.lo = q11EdgeS000G013082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P03.a.hi = N3.frac (1712473322511) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712473322511 : Int) * 1099511627776 = (1712473322511 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082P03AtanValue.hi = q11EdgeS000G013082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P03_exact : edge (q11EdgeS000G013082X - pinnedEdge 3) q11EdgeS000G013082Y = q11EdgeS000G013082P03 := by
  rw [q11EdgeS000G013082P03U_exact]
  exact q11EdgeS000G013082P03AtU_exact

end Li2Lean.P0.Q11Data
end
