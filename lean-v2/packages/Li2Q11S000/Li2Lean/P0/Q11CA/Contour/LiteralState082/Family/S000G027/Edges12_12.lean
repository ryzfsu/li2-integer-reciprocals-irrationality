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
def q11EdgeS000G027082F03U : Rat := ((1846215846618063563469 : Rat) / 312639066994466405000)
def q11EdgeS000G027082F03LogArgument : Rat := ((3408740852686678604074297878035998591313961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082F03AtanArgument : Rat := ((615405282206021187823 : Rat) / 5032123287500000000)
theorem q11EdgeS000G027082F03U_exact : q11EdgeS000G027082X + frequencyEdge 3 = q11EdgeS000G027082F03U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 2 + (7 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (1846215846618063563469 : Int) * 312639066994466405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G027082X + frequencyEdge 3) = N3.frac (1846215846618063563469) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082F03U = N3.frac (1846215846618063563469) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1846215846618063563469 : Int) * 312639066994466405000 = (1846215846618063563469 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X + frequencyEdge 3) = q11EdgeS000G027082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082F03LogArgument_exact : q11EdgeS000G027082F03U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082F03LogArgument := by
  have hBridge1 : q11EdgeS000G027082F03U = N3.frac (1846215846618063563469) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846215846618063563469 : Int) * (1846215846618063563469 : Int) * (97743186211170453044118890673624025000000 : Int) = (3408512952303653205805391628035998591313961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082F03U * q11EdgeS000G027082F03U) = N3.frac (3408512952303653205805391628035998591313961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03U ^ 2) = (q11EdgeS000G027082F03U * q11EdgeS000G027082F03U) := pow_two q11EdgeS000G027082F03U
  have hBridge8 : (q11EdgeS000G027082F03U ^ 2) = N3.frac (3408512952303653205805391628035998591313961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3408512952303653205805391628035998591313961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (3408740852686678604074297878035998591313961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082F03U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (3408740852686678604074297878035998591313961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082F03LogArgument = N3.frac (3408740852686678604074297878035998591313961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3408740852686678604074297878035998591313961 : Int) * 97743186211170453044118890673624025000000 = (3408740852686678604074297878035998591313961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082F03U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082F03AtanArgument_exact : q11EdgeS000G027082F03U / q11EdgeS000G027082Y = q11EdgeS000G027082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G027082F03U = N3.frac (1846215846618063563469) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1846215846618063563469 : Int) * 62527813398893281 * (5032123287500000000 : Int) = (615405282206021187823 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082F03U / q11EdgeS000G027082Y) = N3.frac (615405282206021187823) (5032123287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082F03AtanArgument = N3.frac (615405282206021187823) (5032123287500000000) := rfl
  have hInt10 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (615405282206021187823 : Int) * 5032123287500000000 = (615405282206021187823 : Int) * 5032123287500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082F03U / q11EdgeS000G027082Y) = q11EdgeS000G027082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082F03LogK : Int := 5
def q11EdgeS000G027082F03LogDown : Rat := ((37446166455 : Rat) / 34359738368)
def q11EdgeS000G027082F03LogUp : Rat := ((1198277326561 : Rat) / 1099511627776)
def q11EdgeS000G027082F03LogY : Rat := ((3086428087 : Rat) / 71805904823)
theorem q11EdgeS000G027082F03LogK_exact : logRed q11EdgeS000G027082F03LogArgument = q11EdgeS000G027082F03LogK := by
  have hBridge1 : q11EdgeS000G027082F03LogArgument = N3.frac (3408740852686678604074297878035998591313961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13110061923748294059437049760268544391641 : Int) * 3408740852686678604074297878035998591313961 + (-457206332154800536694905144508205822141263 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082F03LogArgument.num = (3408740852686678604074297878035998591313961 : Int) ∧ q11EdgeS000G027082F03LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (13110061923748294059437049760268544391641) (-457206332154800536694905144508205822141263) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3408740852686678604074297878035998591313961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3408740852686678604074297878035998591313961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3408740852686678604074297878035998591313961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127781958757454497411804501555968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3408740852686678604074297878035998591313961 : Int) * 1 * (3127781958757454497411804501555968800000000 : Int) = (3408740852686678604074297878035998591313961 : Int) * 97743186211170453044118890673624025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082F03LogArgument / pow2z (5 : Int)) = N3.frac (3408740852686678604074297878035998591313961) (3127781958757454497411804501555968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3127781958757454497411804501555968800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127781958757454497411804501555968799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3408740852686678604074297878035998591313961 : Int) * 3 ≤ (4 : Int) * 3127781958757454497411804501555968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2284905276969782177424324372115879426058117 rfl
  have hBridge42 : (q11EdgeS000G027082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3127781958757454497411804501555968800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127781958757454497411804501555968799999999 rfl
  have hInt45 : (2 : Int) * 3127781958757454497411804501555968800000000 ≤ (3408740852686678604074297878035998591313961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3970658640545126817399284630996058173941883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G027082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3408740852686678604074297878035998591313961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G027082F03LogDown_exact : rdn (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK) = q11EdgeS000G027082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogArgument = N3.frac (3408740852686678604074297878035998591313961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127781958757454497411804501555968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3408740852686678604074297878035998591313961 : Int) * 1 * (3127781958757454497411804501555968800000000 : Int) = (3408740852686678604074297878035998591313961 : Int) * 97743186211170453044118890673624025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK) = N3.frac (3408740852686678604074297878035998591313961) (3127781958757454497411804501555968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127781958757454497411804501555968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198277326560 : Int) * 3127781958757454497411804501555968800000000 ≤ (3408740852686678604074297878035998591313961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1597460247217148013803875186484905784180736 rfl
  have hInt18 : (3408740852686678604074297878035998591313961 : Int) * 1099511627776 < ((1198277326560 : Int)+1) * 3127781958757454497411804501555968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530321711540306483607929315071063015819263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK)) = N3.frac (1198277326560) 1099511627776 := root129_rdn_cert (1198277326560 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F03LogDown = N3.frac (37446166455) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198277326560 : Int) * 34359738368 = (37446166455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK)) = q11EdgeS000G027082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F03LogUp_exact : rup (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK) = q11EdgeS000G027082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogArgument = N3.frac (3408740852686678604074297878035998591313961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3127781958757454497411804501555968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3408740852686678604074297878035998591313961 : Int) * 1 * (3127781958757454497411804501555968800000000 : Int) = (3408740852686678604074297878035998591313961 : Int) * 97743186211170453044118890673624025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK) = N3.frac (3408740852686678604074297878035998591313961) (3127781958757454497411804501555968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3127781958757454497411804501555968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198277326561 : Int)-1) * 3127781958757454497411804501555968800000000 < (3408740852686678604074297878035998591313961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597460247217148013803875186484905784180735 rfl
  have hInt18 : (3408740852686678604074297878035998591313961 : Int) * 1099511627776 ≤ (1198277326561 : Int) * 3127781958757454497411804501555968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1530321711540306483607929315071063015819264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK)) = N3.frac (1198277326561) 1099511627776 := root129_rup_cert (1198277326561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F03LogUp = N3.frac (1198277326561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198277326561 : Int) * 1099511627776 = (1198277326561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082F03LogArgument / pow2z q11EdgeS000G027082F03LogK)) = q11EdgeS000G027082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F03LogY_exact : logCoordinate q11EdgeS000G027082F03LogDown = q11EdgeS000G027082F03LogY := by
  have hBridge1 : q11EdgeS000G027082F03LogDown = N3.frac (37446166455) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((37446166455 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (3086428087 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082F03LogDown - (1 : Rat)) = N3.frac (3086428087) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((37446166455 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (71805904823 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082F03LogDown + (1 : Rat)) = N3.frac (71805904823) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3086428087 : Int) * 34359738368 * (71805904823 : Int) = (3086428087 : Int) * 34359738368 * (71805904823 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082F03LogDown - (1 : Rat)) / (q11EdgeS000G027082F03LogDown + (1 : Rat))) = N3.frac (3086428087) (71805904823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082F03LogDown = ((q11EdgeS000G027082F03LogDown - (1 : Rat)) / (q11EdgeS000G027082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082F03LogDown = N3.frac (3086428087) (71805904823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt23 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3086428087 : Int) * 71805904823 = (3086428087 : Int) * 71805904823 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082F03LogDown = q11EdgeS000G027082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082F03LogH0 : Rat := ((12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932 : Rat) / 12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785)
def q11EdgeS000G027082F03LogH1 : Rat := ((817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763 : Rat) / 2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665)
def q11EdgeS000G027082F03LogH2 : Rat := ((95119105750493665816488498020379176407911796847481026416362677576032 : Rat) / 474967827888310807096742711094355777860640446960235459163329272011385)
def q11EdgeS000G027082F03LogH3 : Rat := ((2635726802697016152856828069595807884129715279 : Rat) / 18423573487759395676028257156667490257336045013)
def q11EdgeS000G027082F03LogH4 : Rat := ((56802701986973083590740 : Rat) / 510452708777523731471571)
def q11EdgeS000G027082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F03LogP1 : Rat := ((9526038336222479569 : Rat) / 5156087967449734661329)
def q11EdgeS000G027082F03LogP2 : Rat := ((90745406383180346702591011526622425761 : Rat) / 26585243128079936040444815521886710328046241)
def q11EdgeS000G027082F03LogP3 : Rat := ((864444220042264087191512978715286131824316963005041777009 : Rat) / 137075852204418703346823293245124322614903447896171849686386514289)
def q11EdgeS000G027082F03LogP4 : Rat := ((8234728779648548412321943284985913948930076038921072950718048056399956429121 : Rat) / 706775152179121462523836513603494793869334083175977277359729474410876994328556234230081)
def q11EdgeS000G027082F03LogP5 : Rat := ((78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849 : Rat) / 3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649)
def q11EdgeS000G027082F03LogP6 : Rat := ((747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081 : Rat) / 18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521)
theorem q11EdgeS000G027082F03LogH6_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 6 0 = q11EdgeS000G027082F03LogH6 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082F03LogH5_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 5 1 = q11EdgeS000G027082F03LogH5 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9526038336222479569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5156087967449734661329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH6)) = q11EdgeS000G027082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 5 0 q11EdgeS000G027082F03LogH6 q11EdgeS000G027082F03LogH5 q11EdgeS000G027082F03LogH6_exact hBridge32
theorem q11EdgeS000G027082F03LogH4_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 4 2 = q11EdgeS000G027082F03LogH4 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH4 = N3.frac (56802701986973083590740) (510452708777523731471571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56716967641947081274619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9526038336222479569 : Int) * (1 : Int) * (56716967641947081274619 : Int) = (9526038336222479569 : Int) * 5156087967449734661329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH5) = N3.frac (9526038336222479569) (56716967641947081274619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56716967641947081274619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510452708777523731471571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56716967641947081274619 + (9526038336222479569 : Int) * 9) * (510452708777523731471571 : Int) = (56802701986973083590740 : Int) * 9 * 56716967641947081274619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH5)) = N3.frac (56802701986973083590740) (510452708777523731471571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510452708777523731471571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510452708777523731471571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56802701986973083590740 : Int) * 510452708777523731471571 = (56802701986973083590740 : Int) * 510452708777523731471571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH5)) = q11EdgeS000G027082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 4 1 q11EdgeS000G027082F03LogH5 q11EdgeS000G027082F03LogH4 q11EdgeS000G027082F03LogH5_exact hBridge32
theorem q11EdgeS000G027082F03LogH3_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 3 3 = q11EdgeS000G027082F03LogH3 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH3 = N3.frac (2635726802697016152856828069595807884129715279) (18423573487759395676028257156667490257336045013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F03LogH4 = N3.frac (56802701986973083590740) (510452708777523731471571) := rfl
  have hInt19 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510452708777523731471571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2631939069679913668004036736666784322476577859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9526038336222479569 : Int) * (56802701986973083590740 : Int) * (2631939069679913668004036736666784322476577859 : Int) = (541104716728926407541618989860508807591060 : Int) * 5156087967449734661329 * 510452708777523731471571 := rfl
  have hBridge23 : ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH4) = N3.frac (541104716728926407541618989860508807591060) (2631939069679913668004036736666784322476577859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2631939069679913668004036736666784322476577859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18423573487759395676028257156667490257336045013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2631939069679913668004036736666784322476577859 + (541104716728926407541618989860508807591060 : Int) * 7) * (18423573487759395676028257156667490257336045013 : Int) = (2635726802697016152856828069595807884129715279 : Int) * 7 * 2631939069679913668004036736666784322476577859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH4)) = N3.frac (2635726802697016152856828069595807884129715279) (18423573487759395676028257156667490257336045013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18423573487759395676028257156667490257336045013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18423573487759395676028257156667490257336045013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2635726802697016152856828069595807884129715279 : Int) * 18423573487759395676028257156667490257336045013 = (2635726802697016152856828069595807884129715279 : Int) * 18423573487759395676028257156667490257336045013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH4)) = q11EdgeS000G027082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 3 2 q11EdgeS000G027082F03LogH4 q11EdgeS000G027082F03LogH3 q11EdgeS000G027082F03LogH4_exact hBridge32
theorem q11EdgeS000G027082F03LogH2_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 2 4 = q11EdgeS000G027082F03LogH2 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH2 = N3.frac (95119105750493665816488498020379176407911796847481026416362677576032) (474967827888310807096742711094355777860640446960235459163329272011385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F03LogH3 = N3.frac (2635726802697016152856828069595807884129715279) (18423573487759395676028257156667490257336045013) := rfl
  have hInt19 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18423573487759395676028257156667490257336045013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94993565577662161419348542218871155572128089392047091832665854402277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9526038336222479569 : Int) * (2635726802697016152856828069595807884129715279 : Int) * (94993565577662161419348542218871155572128089392047091832665854402277 : Int) = (25108034566300879427991160301604167156741491086786916739364634751 : Int) * 5156087967449734661329 * 18423573487759395676028257156667490257336045013 := rfl
  have hBridge23 : ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH3) = N3.frac (25108034566300879427991160301604167156741491086786916739364634751) (94993565577662161419348542218871155572128089392047091832665854402277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94993565577662161419348542218871155572128089392047091832665854402277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (474967827888310807096742711094355777860640446960235459163329272011385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94993565577662161419348542218871155572128089392047091832665854402277 + (25108034566300879427991160301604167156741491086786916739364634751 : Int) * 5) * (474967827888310807096742711094355777860640446960235459163329272011385 : Int) = (95119105750493665816488498020379176407911796847481026416362677576032 : Int) * 5 * 94993565577662161419348542218871155572128089392047091832665854402277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH3)) = N3.frac (95119105750493665816488498020379176407911796847481026416362677576032) (474967827888310807096742711094355777860640446960235459163329272011385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (474967827888310807096742711094355777860640446960235459163329272011385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (474967827888310807096742711094355777860640446960235459163329272011385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95119105750493665816488498020379176407911796847481026416362677576032 : Int) * 474967827888310807096742711094355777860640446960235459163329272011385 = (95119105750493665816488498020379176407911796847481026416362677576032 : Int) * 474967827888310807096742711094355777860640446960235459163329272011385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH3)) = q11EdgeS000G027082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 2 3 q11EdgeS000G027082F03LogH3 q11EdgeS000G027082F03LogH2 q11EdgeS000G027082F03LogH3_exact hBridge32
theorem q11EdgeS000G027082F03LogH1_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 1 5 = q11EdgeS000G027082F03LogH1 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH1 = N3.frac (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763) (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F03LogH2 = N3.frac (95119105750493665816488498020379176407911796847481026416362677576032) (474967827888310807096742711094355777860640446960235459163329272011385) := rfl
  have hInt19 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (474967827888310807096742711094355777860640446960235459163329272011385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9526038336222479569 : Int) * (95119105750493665816488498020379176407911796847481026416362677576032 : Int) * (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) = (906108247886402769144077425353274537850905862859555387427542701761678369817553564090208 : Int) * 5156087967449734661329 * 474967827888310807096742711094355777860640446960235459163329272011385 := rfl
  have hBridge23 : ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH2) = N3.frac (906108247886402769144077425353274537850905862859555387427542701761678369817553564090208) (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 + (906108247886402769144077425353274537850905862859555387427542701761678369817553564090208 : Int) * 3) * (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) = (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763 : Int) * 3 * 2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH2)) = N3.frac (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763) (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763 : Int) * 2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 = (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763 : Int) * 2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH2)) = q11EdgeS000G027082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 1 4 q11EdgeS000G027082F03LogH2 q11EdgeS000G027082F03LogH1 q11EdgeS000G027082F03LogH2_exact hBridge32
theorem q11EdgeS000G027082F03LogH0_exact : hsum (q11EdgeS000G027082F03LogY ^ 2) 0 6 = q11EdgeS000G027082F03LogH0 := by
  have hBridge1 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt2 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge6 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge8 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F03LogH0 = N3.frac (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932) (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F03LogH1 = N3.frac (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763) (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665) := rfl
  have hInt19 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9526038336222479569 : Int) * (817231409014771691984175250637389761456931771931113310737915085646324606819300004099833763 : Int) * (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) = (7784977731839828419779706463580223367194900721766145141930899941642745962273971248699225923358967616563888147 : Int) * 5156087967449734661329 * 2448975902300655867645093519636109460757242598204761266051462628833688785348447351607230665 := rfl
  have hBridge23 : ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH1) = N3.frac (7784977731839828419779706463580223367194900721766145141930899941642745962273971248699225923358967616563888147) (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 + (7784977731839828419779706463580223367194900721766145141930899941642745962273971248699225923358967616563888147 : Int) * 1) * (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) = (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932 : Int) * 1 * 12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH1)) = N3.frac (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932) (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932 : Int) * 12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 = (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932 : Int) * 12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F03LogY ^ 2) * q11EdgeS000G027082F03LogH1)) = q11EdgeS000G027082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 0 5 q11EdgeS000G027082F03LogH1 q11EdgeS000G027082F03LogH0 q11EdgeS000G027082F03LogH1_exact hBridge32
theorem q11EdgeS000G027082F03LogP0_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F03LogP0 := by
  have hBridge1 : q11EdgeS000G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082F03LogP1_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F03LogP1 := by
  have hBridge1 : q11EdgeS000G027082F03LogP1 = N3.frac (9526038336222479569) (5156087967449734661329) := rfl
  have hBridge2 : q11EdgeS000G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt4 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge8 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge10 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9526038336222479569 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 1 * 5156087967449734661329 := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogP0 * (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9526038336222479569 : Int) * 5156087967449734661329 = (9526038336222479569 : Int) * 5156087967449734661329 := rfl
  have hBridge19 : (q11EdgeS000G027082F03LogP0 * (q11EdgeS000G027082F03LogY ^ 2)) = q11EdgeS000G027082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 0 q11EdgeS000G027082F03LogP0 q11EdgeS000G027082F03LogP1 q11EdgeS000G027082F03LogP0_exact hBridge19
theorem q11EdgeS000G027082F03LogP2_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F03LogP2 := by
  have hBridge1 : q11EdgeS000G027082F03LogP2 = N3.frac (90745406383180346702591011526622425761) (26585243128079936040444815521886710328046241) := rfl
  have hBridge2 : q11EdgeS000G027082F03LogP1 = N3.frac (9526038336222479569) (5156087967449734661329) := rfl
  have hBridge3 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt4 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge8 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge10 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge9.trans hBridge8
  have hInt11 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26585243128079936040444815521886710328046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9526038336222479569 : Int) * (9526038336222479569 : Int) * (26585243128079936040444815521886710328046241 : Int) = (90745406383180346702591011526622425761 : Int) * 5156087967449734661329 * 5156087967449734661329 := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogP1 * (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (90745406383180346702591011526622425761) (26585243128079936040444815521886710328046241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26585243128079936040444815521886710328046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26585243128079936040444815521886710328046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90745406383180346702591011526622425761 : Int) * 26585243128079936040444815521886710328046241 = (90745406383180346702591011526622425761 : Int) * 26585243128079936040444815521886710328046241 := rfl
  have hBridge19 : (q11EdgeS000G027082F03LogP1 * (q11EdgeS000G027082F03LogY ^ 2)) = q11EdgeS000G027082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 1 q11EdgeS000G027082F03LogP1 q11EdgeS000G027082F03LogP2 q11EdgeS000G027082F03LogP1_exact hBridge19
theorem q11EdgeS000G027082F03LogP3_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F03LogP3 := by
  have hBridge1 : q11EdgeS000G027082F03LogP3 = N3.frac (864444220042264087191512978715286131824316963005041777009) (137075852204418703346823293245124322614903447896171849686386514289) := rfl
  have hBridge2 : q11EdgeS000G027082F03LogP2 = N3.frac (90745406383180346702591011526622425761) (26585243128079936040444815521886710328046241) := rfl
  have hBridge3 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt4 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge8 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge10 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge9.trans hBridge8
  have hInt11 : (26585243128079936040444815521886710328046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137075852204418703346823293245124322614903447896171849686386514289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90745406383180346702591011526622425761 : Int) * (9526038336222479569 : Int) * (137075852204418703346823293245124322614903447896171849686386514289 : Int) = (864444220042264087191512978715286131824316963005041777009 : Int) * 26585243128079936040444815521886710328046241 * 5156087967449734661329 := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogP2 * (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (864444220042264087191512978715286131824316963005041777009) (137075852204418703346823293245124322614903447896171849686386514289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137075852204418703346823293245124322614903447896171849686386514289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137075852204418703346823293245124322614903447896171849686386514289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (864444220042264087191512978715286131824316963005041777009 : Int) * 137075852204418703346823293245124322614903447896171849686386514289 = (864444220042264087191512978715286131824316963005041777009 : Int) * 137075852204418703346823293245124322614903447896171849686386514289 := rfl
  have hBridge19 : (q11EdgeS000G027082F03LogP2 * (q11EdgeS000G027082F03LogY ^ 2)) = q11EdgeS000G027082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 2 q11EdgeS000G027082F03LogP2 q11EdgeS000G027082F03LogP3 q11EdgeS000G027082F03LogP2_exact hBridge19
theorem q11EdgeS000G027082F03LogP4_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F03LogP4 := by
  have hBridge1 : q11EdgeS000G027082F03LogP4 = N3.frac (8234728779648548412321943284985913948930076038921072950718048056399956429121) (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081) := rfl
  have hBridge2 : q11EdgeS000G027082F03LogP3 = N3.frac (864444220042264087191512978715286131824316963005041777009) (137075852204418703346823293245124322614903447896171849686386514289) := rfl
  have hBridge3 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt4 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge8 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge10 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge9.trans hBridge8
  have hInt11 : (137075852204418703346823293245124322614903447896171849686386514289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (864444220042264087191512978715286131824316963005041777009 : Int) * (9526038336222479569 : Int) * (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 : Int) = (8234728779648548412321943284985913948930076038921072950718048056399956429121 : Int) * 137075852204418703346823293245124322614903447896171849686386514289 * 5156087967449734661329 := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogP3 * (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (8234728779648548412321943284985913948930076038921072950718048056399956429121) (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8234728779648548412321943284985913948930076038921072950718048056399956429121 : Int) * 706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 = (8234728779648548412321943284985913948930076038921072950718048056399956429121 : Int) * 706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 := rfl
  have hBridge19 : (q11EdgeS000G027082F03LogP3 * (q11EdgeS000G027082F03LogY ^ 2)) = q11EdgeS000G027082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 3 q11EdgeS000G027082F03LogP3 q11EdgeS000G027082F03LogP4 q11EdgeS000G027082F03LogP3_exact hBridge19
theorem q11EdgeS000G027082F03LogP5_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F03LogP5 := by
  have hBridge1 : q11EdgeS000G027082F03LogP5 = N3.frac (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849) (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649) := rfl
  have hBridge2 : q11EdgeS000G027082F03LogP4 = N3.frac (8234728779648548412321943284985913948930076038921072950718048056399956429121) (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081) := rfl
  have hBridge3 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt4 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge8 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge10 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge9.trans hBridge8
  have hInt11 : (706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8234728779648548412321943284985913948930076038921072950718048056399956429121 : Int) * (9526038336222479569 : Int) * (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 : Int) = (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849 : Int) * 706775152179121462523836513603494793869334083175977277359729474410876994328556234230081 * 5156087967449734661329 := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogP4 * (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849) (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849 : Int) * 3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 = (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849 : Int) * 3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 := rfl
  have hBridge19 : (q11EdgeS000G027082F03LogP4 * (q11EdgeS000G027082F03LogY ^ 2)) = q11EdgeS000G027082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 4 q11EdgeS000G027082F03LogP4 q11EdgeS000G027082F03LogP5 q11EdgeS000G027082F03LogP4_exact hBridge19
theorem q11EdgeS000G027082F03LogP6_exact : (q11EdgeS000G027082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F03LogP6 := by
  have hBridge1 : q11EdgeS000G027082F03LogP6 = N3.frac (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081) (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521) := rfl
  have hBridge2 : q11EdgeS000G027082F03LogP5 = N3.frac (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849) (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649) := rfl
  have hBridge3 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hInt4 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge8 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge10 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge9.trans hBridge8
  have hInt11 : (3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78444342043326627692258871529042609728791160836586220335069152047449584664645462780625619128849 : Int) * (9526038336222479569 : Int) * (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 : Int) = (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081 : Int) * 3644194857843223285251624525759124095852050669078273212635827530927134718851830980634784845290324075599237649 * 5156087967449734661329 := rfl
  have hBridge15 : (q11EdgeS000G027082F03LogP5 * (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081) (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081 : Int) * 18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 = (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081 : Int) * 18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 := rfl
  have hBridge19 : (q11EdgeS000G027082F03LogP5 * (q11EdgeS000G027082F03LogY ^ 2)) = q11EdgeS000G027082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03LogY ^ 2) 5 q11EdgeS000G027082F03LogP5 q11EdgeS000G027082F03LogP6 q11EdgeS000G027082F03LogP5_exact hBridge19
def q11EdgeS000G027082F03LogPositive : QI := ⟨((3905195658199 : Rat) / 1099511627776), ((3905195658201 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F03LogPositive_exact : logPos q11EdgeS000G027082F03LogArgument q11EdgeS000G027082F03LogK = q11EdgeS000G027082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082F03LogArgument q11EdgeS000G027082F03LogK q11EdgeS000G027082F03LogDown q11EdgeS000G027082F03LogUp q11EdgeS000G027082F03LogY q11EdgeS000G027082F03LogH0 q11EdgeS000G027082F03LogP6 q11EdgeS000G027082F03LogPositive
    q11EdgeS000G027082F03LogDown_exact q11EdgeS000G027082F03LogUp_exact q11EdgeS000G027082F03LogY_exact q11EdgeS000G027082F03LogH0_exact q11EdgeS000G027082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03LogDown = N3.frac (37446166455) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G027082F03LogUp = N3.frac (1198277326561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082F03LogY = N3.frac (3086428087) (71805904823) := rfl
  have hBridge7 : q11EdgeS000G027082F03LogH0 = N3.frac (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932) (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785) := rfl
  have hBridge8 : q11EdgeS000G027082F03LogP6 = N3.frac (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081) (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (37446166455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37446166454 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (71805904823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71805904822 rfl
  have hInt15 : (0 : Int) * 71805904823 ≤ (3086428087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3086428087 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G027082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3086428087 : Int) * (12634920160158608511816658688218945215494550469077982826925073294604164546783868319148228714854331889567922341932 : Int) * (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) = (38996772459316067685708206769811528518616648163201311190325206060999919004363356698728573021826324057582217810373742644084 : Int) * 71805904823 * 12627135182426768683396878981755364992127355568356216681783142394662521800821594347899529488930972921951358453785 := rfl
  have hBridge21 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0) = N3.frac (38996772459316067685708206769811528518616648163201311190325206060999919004363356698728573021826324057582217810373742644084) (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (38996772459316067685708206769811528518616648163201311190325206060999919004363356698728573021826324057582217810373742644084 : Int) * (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) = (77993544918632135371416413539623057037233296326402622380650412121999838008726713397457146043652648115164435620747485288168 : Int) * 1 * 906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) = N3.frac (77993544918632135371416413539623057037233296326402622380650412121999838008726713397457146043652648115164435620747485288168) (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1349217819073129782698159028281244636444557428325494678038153879678683697470067648862390792221421785529472284851881795935333058262111843437783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3086428087 : Int) * (747263809564478291774345108076956056028158931862358830635144889346502855075402433442120137982389626849408480986081 : Int) * (1349217819073129782698159028281244636444557428325494678038153879678683697470067648862390792221421785529472284851881795935333058262111843437783 : Int) = (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * 71805904823 * 18789789257567639893789115108039067407721862978988488834158087741177626375693022981328010000242731507561053115202547719803601175521 := rfl
  have hBridge31 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) = N3.frac (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047) (1349217819073129782698159028281244636444557428325494678038153879678683697470067648862390792221421785529472284851881795935333058262111843437783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (71805904823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3086428087 : Int) * (3086428087 : Int) * (5156087967449734661329 : Int) = (9526038336222479569 : Int) * 71805904823 * 71805904823 := rfl
  have hBridge36 : (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) = N3.frac (9526038336222479569) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G027082F03LogY ^ 2) = (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogY) := pow_two q11EdgeS000G027082F03LogY
  have hBridge38 : (q11EdgeS000G027082F03LogY ^ 2) = N3.frac (9526038336222479569) (5156087967449734661329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5156087967449734661329 - (9526038336222479569 : Int) * 1) * (5156087967449734661329 : Int) = (5146561929113512181760 : Int) * 1 * 5156087967449734661329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2)) = N3.frac (5146561929113512181760) (5156087967449734661329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1349217819073129782698159028281244636444557428325494678038153879678683697470067648862390792221421785529472284851881795935333058262111843437783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5156087967449734661329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1346725095762444642166218480613415768007853173395320501734336394042448216890962937072212800061256111234187130951201777519823385054894641643520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5146561929113512181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * 5156087967449734661329 * (1346725095762444642166218480613415768007853173395320501734336394042448216890962937072212800061256111234187130951201777519823385054894641643520 : Int) = (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * 1349217819073129782698159028281244636444557428325494678038153879678683697470067648862390792221421785529472284851881795935333058262111843437783 * (5146561929113512181760 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))) = N3.frac (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047) (1346725095762444642166218480613415768007853173395320501734336394042448216890962937072212800061256111234187130951201777519823385054894641643520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1346725095762444642166218480613415768007853173395320501734336394042448216890962937072212800061256111234187130951201777519823385054894641643520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * (673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 : Int) = (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * 1 * 1346725095762444642166218480613415768007853173395320501734336394042448216890962937072212800061256111234187130951201777519823385054894641643520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2)))) = N3.frac (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047) (673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G027082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G027082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G027082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G027082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198277326561 : Int) * 34359738368 - (37446166455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS000G027082F03LogUp - q11EdgeS000G027082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198277326560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37446166455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1198277326560 : Int) = (1 : Int) * 1099511627776 * (37446166455 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G027082F03LogUp - q11EdgeS000G027082F03LogDown) / q11EdgeS000G027082F03LogDown) = N3.frac (1) (1198277326560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((77993544918632135371416413539623057037233296326402622380650412121999838008726713397457146043652648115164435620747485288168 : Int) * 673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 - (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * 906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055) * (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) = (13379953633161225070741024437910526512277572303684873545835381931950871947343862726468622352694537996132553837877525574492666680888189353535999 : Int) * 906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 * 673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) = N3.frac (13379953633161225070741024437910526512277572303684873545835381931950871947343862726468622352694537996132553837877525574492666680888189353535999) (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G027082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13379953633161225070741024437910526512277572303684873545835381931950871947343862726468622352694537996132553837877525574492666680888189353535999 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560) * (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 : Int) = (10537412732758786550448331744098695742358378911212774659465341076399312154664853759664016910075616900591158613366158362125377387494549238429974449076305785027 : Int) * 155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogK : Rat) * L2.lo)) = N3.frac (10537412732758786550448331744098695742358378911212774659465341076399312154664853759664016910075616900591158613366158362125377387494549238429974449076305785027) (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((77993544918632135371416413539623057037233296326402622380650412121999838008726713397457146043652648115164435620747485288168 : Int) * 673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 + (2306376010238425037234119807599767728790055390199903512944787235793553487130412573403907682697162855685463655051445854457047 : Int) * 906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055) * (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) = (13379953633161226136286741168062893714440923414777564246840972204306294927835565663090333406945146908737903243966764901176875314656174112691713 : Int) * 906702867096491294247433312499174892094323038236065565612485200716993343634957966948388364448659273650429452568042154105055 * 673362547881222321083109240306707884003926586697660250867168197021224108445481468536106400030628055617093565475600888759911692527447320821760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) = N3.frac (13379953633161226136286741168062893714440923414777564246840972204306294927835565663090333406945146908737903243966764901176875314656174112691713) (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198277326560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13379953633161226136286741168062893714440923414777564246840972204306294927835565663090333406945146908737903243966764901176875314656174112691713 : Int) * 1198277326560 + (1 : Int) * 155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560) * (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) = (13379953633291034774999036654234275014745086887728545793390414175373540466047681735169061214624412806911700599012621869014706123543860891801089 : Int) * 155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 * 1198277326560 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogUp - q11EdgeS000G027082F03LogDown) / q11EdgeS000G027082F03LogDown)) = N3.frac (13379953633291034774999036654234275014745086887728545793390414175373540466047681735169061214624412806911700599012621869014706123543860891801089) (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G027082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13379953633291034774999036654234275014745086887728545793390414175373540466047681735169061214624412806911700599012621869014706123543860891801089 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560) * (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 : Int) = (10537412732761262474082588983614506904988813057266049192805405458018927063044511472147612809794557748120347716553156189631629342732509873897175453197498748733 : Int) * 155546748560562356170198234510849521204907041527159517950315853511902769050906219231840578407075080847548613624863805303539600973840331109826560 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogUp - q11EdgeS000G027082F03LogDown) / q11EdgeS000G027082F03LogDown)) + ((q11EdgeS000G027082F03LogK : Rat) * L2.hi)) = N3.frac (10537412732761262474082588983614506904988813057266049192805405458018927063044511472147612809794557748120347716553156189631629342732509873897175453197498748733) (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905195658199 : Int) * 2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 ≤ (10537412732758786550448331744098695742358378911212774659465341076399312154664853759664016910075616900591158613366158362125377387494549238429974449076305785027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1920685141789434898527076244829985052357843588340917238286862993529677448366654173911745522073922991661138476954209099522052430308894745177793327762298109952 rfl
  have hInt114 : (10537412732758786550448331744098695742358378911212774659465341076399312154664853759664016910075616900591158613366158362125377387494549238429974449076305785027 : Int) * 1099511627776 < ((3905195658199 : Int)+1) * 2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046133640264748225446736516683715837323153144888901448204451961455040284080134980748299689853015653654959042440928788500172014535166746022206672237701890047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogK : Rat) * L2.lo))) = N3.frac (3905195658199) 1099511627776 := root129_rdn_cert (3905195658199 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905195658201 : Int)-1) * 2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 < (10537412732761262474082588983614506904988813057266049192805405458018927063044511472147612809794557748120347716553156189631629342732509873897175453197498748733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1676173185086498871295104996135994007285255022852068943017191201339513774470988417023612475622722864802651597533825331972615714618367553852353231144047607807 rfl
  have hInt118 : (10537412732761262474082588983614506904988813057266049192805405458018927063044511472147612809794557748120347716553156189631629342732509873897175453197498748733 : Int) * 1099511627776 ≤ (3905195658201 : Int) * 2966818782054183123973812761513700889680996733229818686491314954984717732446789154660045211926938645316097519395137888022224444844061491200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1290645596967684252678707765377706882395741710377749743474123753645203957975800737636432736304215780513445921861312556049608730225693937347646768855952392192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogUp - q11EdgeS000G027082F03LogDown) / q11EdgeS000G027082F03LogDown)) + ((q11EdgeS000G027082F03LogK : Rat) * L2.hi))) = N3.frac (3905195658201) 1099511627776 := root129_rup_cert (3905195658201 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G027082F03LogPositive.lo = N3.frac (3905195658199) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G027082F03LogPositive.hi = N3.frac (3905195658201) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905195658199 : Int) * 1099511627776 = (3905195658199 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogK : Rat) * L2.lo))) = q11EdgeS000G027082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905195658201 : Int) * 1099511627776 = (3905195658201 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082F03LogY * q11EdgeS000G027082F03LogP6) / ((1 : Rat) - (q11EdgeS000G027082F03LogY ^ 2))))) + ((q11EdgeS000G027082F03LogUp - q11EdgeS000G027082F03LogDown) / q11EdgeS000G027082F03LogDown)) + ((q11EdgeS000G027082F03LogK : Rat) * L2.hi))) = q11EdgeS000G027082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G027082F03LogValue : QI := ⟨((3905195658199 : Rat) / 1099511627776), ((3905195658201 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F03LogValue_exact : logI q11EdgeS000G027082F03LogArgument = q11EdgeS000G027082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082F03LogArgument q11EdgeS000G027082F03LogK q11EdgeS000G027082F03LogPositive q11EdgeS000G027082F03LogValue q11EdgeS000G027082F03LogK_exact q11EdgeS000G027082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03LogArgument = N3.frac (3408740852686678604074297878035998591313961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (3408740852686678604074297878035998591313961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3408740852686678604074297878035998591313960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F03LogPositive.lo = N3.frac (3905195658199) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082F03LogPositive.hi = N3.frac (3905195658201) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082F03LogValue.lo = N3.frac (3905195658199) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082F03LogValue.hi = N3.frac (3905195658201) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905195658199 : Int) * 1099511627776 = (3905195658199 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082F03LogPositive.lo = q11EdgeS000G027082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905195658201 : Int) * 1099511627776 = (3905195658201 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082F03LogPositive.hi = q11EdgeS000G027082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082F03AtanMagnitude : Rat := ((615405282206021187823 : Rat) / 5032123287500000000)
def q11EdgeS000G027082F03AtanReduced : Rat := ((5032123287500000000 : Rat) / 615405282206021187823)
def q11EdgeS000G027082F03AtanRatio : Rat := ((5032123287500000000 : Rat) / 615405282206021187823)
def q11EdgeS000G027082F03AtanDown : Rat := ((8990624921 : Rat) / 1099511627776)
def q11EdgeS000G027082F03AtanUp : Rat := ((4495312461 : Rat) / 549755813888)
def q11EdgeS000G027082F03AtanIndex : Nat := 0
theorem q11EdgeS000G027082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082F03AtanArgument = q11EdgeS000G027082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082F03AtanArgument = N3.frac (615405282206021187823) (5032123287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (0 : Int) * 5032123287500000000 ≤ (615405282206021187823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615405282206021187823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082F03AtanMagnitude = N3.frac (615405282206021187823) (5032123287500000000) := rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (615405282206021187823 : Int) * 5032123287500000000 = (615405282206021187823 : Int) * 5032123287500000000 := rfl
  have hBridge11 : q11EdgeS000G027082F03AtanArgument = q11EdgeS000G027082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082F03AtanMagnitude = q11EdgeS000G027082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G027082F03AtanMagnitude = N3.frac (615405282206021187823) (5032123287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (1 : Int) * 5032123287500000000 < (615405282206021187823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610373158918521187822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5032123287500000000 * (615405282206021187823 : Int) = (5032123287500000000 : Int) * 1 * (615405282206021187823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082F03AtanMagnitude) = N3.frac (5032123287500000000) (615405282206021187823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082F03AtanReduced = N3.frac (5032123287500000000) (615405282206021187823) := rfl
  have hInt14 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5032123287500000000 : Int) * 615405282206021187823 = (5032123287500000000 : Int) * 615405282206021187823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082F03AtanMagnitude) = q11EdgeS000G027082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082F03AtanIndex_exact : atIdx q11EdgeS000G027082F03AtanReduced = q11EdgeS000G027082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G027082F03AtanReduced = N3.frac (5032123287500000000) (615405282206021187823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (615405282206021187823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615405282206021187822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5032123287500000000 : Int) * 8 < (1 : Int) * 615405282206021187823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575148295906021187822 rfl
  have hBridge13 : q11EdgeS000G027082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082F03AtanIndex]
theorem q11EdgeS000G027082F03AtanRatio_exact : (q11EdgeS000G027082F03AtanReduced - (q11EdgeS000G027082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082F03AtanReduced * ((q11EdgeS000G027082F03AtanIndex : Rat) / 4)) = q11EdgeS000G027082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G027082F03AtanReduced = N3.frac (5032123287500000000) (615405282206021187823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5032123287500000000 : Int) * 1 - (0 : Int) * 615405282206021187823) * (615405282206021187823 : Int) = (5032123287500000000 : Int) * 615405282206021187823 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082F03AtanReduced - ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5032123287500000000) (615405282206021187823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5032123287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 615405282206021187823 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082F03AtanReduced * ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082F03AtanReduced * ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5032123287500000000 : Int) * 1 * (615405282206021187823 : Int) = (5032123287500000000 : Int) * 615405282206021187823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F03AtanReduced - ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F03AtanReduced * ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5032123287500000000) (615405282206021187823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082F03AtanRatio = N3.frac (5032123287500000000) (615405282206021187823) := rfl
  have hInt35 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (615405282206021187823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5032123287500000000 : Int) * 615405282206021187823 = (5032123287500000000 : Int) * 615405282206021187823 := rfl
  have hBridge38 : ((q11EdgeS000G027082F03AtanReduced - ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F03AtanReduced * ((q11EdgeS000G027082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082F03AtanDown_exact : rdn q11EdgeS000G027082F03AtanRatio = q11EdgeS000G027082F03AtanDown := by
  have hBridge1 : q11EdgeS000G027082F03AtanRatio = N3.frac (5032123287500000000) (615405282206021187823) := rfl
  have hInt2 : 0 < (615405282206021187823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8990624921 : Int) * 615405282206021187823 ≤ (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292149486104514463017 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 < ((8990624921 : Int)+1) * 615405282206021187823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323255796101506724805 rfl
  have hBridge5 : (rdn q11EdgeS000G027082F03AtanRatio) = N3.frac (8990624921) 1099511627776 := root129_rdn_cert (8990624921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8990624921 : Int) * 1099511627776 = (8990624921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082F03AtanRatio) = q11EdgeS000G027082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082F03AtanUp_exact : rup q11EdgeS000G027082F03AtanRatio = q11EdgeS000G027082F03AtanUp := by
  have hBridge1 : q11EdgeS000G027082F03AtanRatio = N3.frac (5032123287500000000) (615405282206021187823) := rfl
  have hInt2 : 0 < (615405282206021187823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8990624922 : Int)-1) * 615405282206021187823 < (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292149486104514463016 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 ≤ (8990624922 : Int) * 615405282206021187823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323255796101506724806 rfl
  have hBridge5 : (rup q11EdgeS000G027082F03AtanRatio) = N3.frac (8990624922) 1099511627776 := root129_rup_cert (8990624922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F03AtanUp = N3.frac (4495312461) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8990624922 : Int) * 549755813888 = (4495312461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082F03AtanRatio) = q11EdgeS000G027082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082F03AtanH0 : Rat := ((8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G027082F03AtanH1 : Rat := ((2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G027082F03AtanH2 : Rat := ((1224366542042631998988324598196750605230944860130050240982330001606941822293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G027082F03AtanH3 : Rat := ((144681138137476465582827120462263592909796987289695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G027082F03AtanH4 : Rat := ((13297456533732689965461767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F03AtanP1 : Rat := ((80831336470106256241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082F03AtanP2 : Rat := ((6533704955543529728836628108928751450081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082F03AtanP3 : Rat := ((528128103657939690171420475913937649124467427419978906205521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082F03AtanP4 : Rat := ((42689300446094077790274791487729344664381673589443961817765626209523560234906561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082F03AtanP5 : Rat := ((3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082F03AtanP6 : Rat := ((278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082F03AtanH6_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 6 0 = q11EdgeS000G027082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082F03AtanH5_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 5 1 = q11EdgeS000G027082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-80831336470106256241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH6)) = q11EdgeS000G027082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F03AtanDown ^ 2) 5 0 q11EdgeS000G027082F03AtanH6 q11EdgeS000G027082F03AtanH5 q11EdgeS000G027082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02e5e0a66ffca74e : q11EdgeS000G027082F03AtanH4 = N3.frac (13297456533732689965461767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanH4_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 4 2 = q11EdgeS000G027082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH4 = N3.frac (13297456533732689965461767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02e5e0a66ffca74e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-80831336470106256241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-80831336470106256241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH5) = N3.frac (-80831336470106256241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-80831336470106256241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297456533732689965461767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH5)) = N3.frac (13297456533732689965461767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297456533732689965461767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297456533732689965461767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH5)) = q11EdgeS000G027082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F03AtanDown ^ 2) 4 1 q11EdgeS000G027082F03AtanH5 q11EdgeS000G027082F03AtanH4 q11EdgeS000G027082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72bce50fb5313497 : q11EdgeS000G027082F03AtanH3 = N3.frac (144681138137476465582827120462263592909796987289695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanH3_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 3 3 = q11EdgeS000G027082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH3 = N3.frac (144681138137476465582827120462263592909796987289695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72bce50fb5313497
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F03AtanH4 = N3.frac (13297456533732689965461767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02e5e0a66ffca74e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-80831336470106256241 : Int) * (13297456533732689965461767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1074851183274759905382568092632290877190637847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH4) = N3.frac (-1074851183274759905382568092632290877190637847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1074851183274759905382568092632290877190637847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681138137476465582827120462263592909796987289695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH4)) = N3.frac (144681138137476465582827120462263592909796987289695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681138137476465582827120462263592909796987289695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681138137476465582827120462263592909796987289695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH4)) = q11EdgeS000G027082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F03AtanDown ^ 2) 3 2 q11EdgeS000G027082F03AtanH4 q11EdgeS000G027082F03AtanH3 q11EdgeS000G027082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3cf596329c4d6bb : q11EdgeS000G027082F03AtanH2 = N3.frac (1224366542042631998988324598196750605230944860130050240982330001606941822293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanH2_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 2 4 = q11EdgeS000G027082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH2 = N3.frac (1224366542042631998988324598196750605230944860130050240982330001606941822293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3cf596329c4d6bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F03AtanH3 = N3.frac (144681138137476465582827120462263592909796987289695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72bce50fb5313497
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-80831336470106256241 : Int) * (144681138137476465582827120462263592909796987289695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-11694769757668282580113963618385247500296080950739399188619177768736495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH3) = N3.frac (-11694769757668282580113963618385247500296080950739399188619177768736495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-11694769757668282580113963618385247500296080950739399188619177768736495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224366542042631998988324598196750605230944860130050240982330001606941822293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH3)) = N3.frac (1224366542042631998988324598196750605230944860130050240982330001606941822293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224366542042631998988324598196750605230944860130050240982330001606941822293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224366542042631998988324598196750605230944860130050240982330001606941822293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH3)) = q11EdgeS000G027082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F03AtanDown ^ 2) 2 3 q11EdgeS000G027082F03AtanH3 q11EdgeS000G027082F03AtanH2 q11EdgeS000G027082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cdb663e70f770f4e : q11EdgeS000G027082F03AtanH1 = N3.frac (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanH1_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 1 5 = q11EdgeS000G027082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH1 = N3.frac (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdb663e70f770f4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F03AtanH2 = N3.frac (1224366542042631998988324598196750605230944860130050240982330001606941822293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3cf596329c4d6bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80831336470106256241 : Int) * (1224366542042631998988324598196750605230944860130050240982330001606941822293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-98967183922588484780977583736377918606790868142915494124562989594214281658872707523252544180613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH2) = N3.frac (-98967183922588484780977583736377918606790868142915494124562989594214281658872707523252544180613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-98967183922588484780977583736377918606790868142915494124562989594214281658872707523252544180613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH2)) = N3.frac (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH2)) = q11EdgeS000G027082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F03AtanDown ^ 2) 1 4 q11EdgeS000G027082F03AtanH2 q11EdgeS000G027082F03AtanH1 q11EdgeS000G027082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff0c7ce48be8412c : q11EdgeS000G027082F03AtanH0 = N3.frac (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanH0_exact : hsum (-q11EdgeS000G027082F03AtanDown ^ 2) 0 6 = q11EdgeS000G027082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge8 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (-80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F03AtanH0 = N3.frac (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff0c7ce48be8412c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F03AtanH1 = N3.frac (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdb663e70f770f4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80831336470106256241 : Int) * (2466966059304728556681469093042096314447516932453791033794708494045069568994980962568997957867564667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-199408163599992618767273598403549751407438495732327792920755613929174539366259185903644046348085146723900189287339836747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH1) = N3.frac (-199408163599992618767273598403549751407438495732327792920755613929174539366259185903644046348085146723900189287339836747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-199408163599992618767273598403549751407438495732327792920755613929174539366259185903644046348085146723900189287339836747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH1)) = N3.frac (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F03AtanDown ^ 2)) * q11EdgeS000G027082F03AtanH1)) = q11EdgeS000G027082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F03AtanDown ^ 2) 0 5 q11EdgeS000G027082F03AtanH1 q11EdgeS000G027082F03AtanH0 q11EdgeS000G027082F03AtanH1_exact hBridge33
theorem q11EdgeS000G027082F03AtanP0_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de8d0d4bfb359734 : q11EdgeS000G027082F03AtanP1 = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanP1_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP1 = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de8d0d4bfb359734
  have hBridge2 : q11EdgeS000G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge10 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (80831336470106256241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03AtanP0 * (q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80831336470106256241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (80831336470106256241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F03AtanP0 * (q11EdgeS000G027082F03AtanDown ^ 2)) = q11EdgeS000G027082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03AtanDown ^ 2) 0 q11EdgeS000G027082F03AtanP0 q11EdgeS000G027082F03AtanP1 q11EdgeS000G027082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d8bfe0f6e6b2acd : q11EdgeS000G027082F03AtanP2 = N3.frac (6533704955543529728836628108928751450081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanP2_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP2 = N3.frac (6533704955543529728836628108928751450081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d8bfe0f6e6b2acd
  have hBridge2 : q11EdgeS000G027082F03AtanP1 = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de8d0d4bfb359734
  have hBridge3 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge10 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80831336470106256241 : Int) * (80831336470106256241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6533704955543529728836628108928751450081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03AtanP1 * (q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (6533704955543529728836628108928751450081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6533704955543529728836628108928751450081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6533704955543529728836628108928751450081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F03AtanP1 * (q11EdgeS000G027082F03AtanDown ^ 2)) = q11EdgeS000G027082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03AtanDown ^ 2) 1 q11EdgeS000G027082F03AtanP1 q11EdgeS000G027082F03AtanP2 q11EdgeS000G027082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dcfa0493a356b637 : q11EdgeS000G027082F03AtanP3 = N3.frac (528128103657939690171420475913937649124467427419978906205521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanP3_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP3 = N3.frac (528128103657939690171420475913937649124467427419978906205521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcfa0493a356b637
  have hBridge2 : q11EdgeS000G027082F03AtanP2 = N3.frac (6533704955543529728836628108928751450081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d8bfe0f6e6b2acd
  have hBridge3 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge10 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6533704955543529728836628108928751450081 : Int) * (80831336470106256241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (528128103657939690171420475913937649124467427419978906205521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03AtanP2 * (q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (528128103657939690171420475913937649124467427419978906205521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528128103657939690171420475913937649124467427419978906205521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (528128103657939690171420475913937649124467427419978906205521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F03AtanP2 * (q11EdgeS000G027082F03AtanDown ^ 2)) = q11EdgeS000G027082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03AtanDown ^ 2) 2 q11EdgeS000G027082F03AtanP2 q11EdgeS000G027082F03AtanP3 q11EdgeS000G027082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f55fe3826dcecf4e : q11EdgeS000G027082F03AtanP4 = N3.frac (42689300446094077790274791487729344664381673589443961817765626209523560234906561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanP4_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP4 = N3.frac (42689300446094077790274791487729344664381673589443961817765626209523560234906561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f55fe3826dcecf4e
  have hBridge2 : q11EdgeS000G027082F03AtanP3 = N3.frac (528128103657939690171420475913937649124467427419978906205521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcfa0493a356b637
  have hBridge3 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge10 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528128103657939690171420475913937649124467427419978906205521 : Int) * (80831336470106256241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (42689300446094077790274791487729344664381673589443961817765626209523560234906561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03AtanP3 * (q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (42689300446094077790274791487729344664381673589443961817765626209523560234906561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42689300446094077790274791487729344664381673589443961817765626209523560234906561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (42689300446094077790274791487729344664381673589443961817765626209523560234906561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F03AtanP3 * (q11EdgeS000G027082F03AtanDown ^ 2)) = q11EdgeS000G027082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03AtanDown ^ 2) 3 q11EdgeS000G027082F03AtanP3 q11EdgeS000G027082F03AtanP4 q11EdgeS000G027082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d2bbf39d5083d75d : q11EdgeS000G027082F03AtanP5 = N3.frac (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanP5_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP5 = N3.frac (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2bbf39d5083d75d
  have hBridge2 : q11EdgeS000G027082F03AtanP4 = N3.frac (42689300446094077790274791487729344664381673589443961817765626209523560234906561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f55fe3826dcecf4e
  have hBridge3 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge10 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42689300446094077790274791487729344664381673589443961817765626209523560234906561 : Int) * (80831336470106256241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03AtanP4 * (q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F03AtanP4 * (q11EdgeS000G027082F03AtanDown ^ 2)) = q11EdgeS000G027082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03AtanDown ^ 2) 4 q11EdgeS000G027082F03AtanP4 q11EdgeS000G027082F03AtanP5 q11EdgeS000G027082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0dd77003fb143332 : q11EdgeS000G027082F03AtanP6 = N3.frac (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanP6_exact : (q11EdgeS000G027082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G027082F03AtanP6 = N3.frac (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0dd77003fb143332
  have hBridge2 : q11EdgeS000G027082F03AtanP5 = N3.frac (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2bbf39d5083d75d
  have hBridge3 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8990624921 : Int) * (8990624921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80831336470106256241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F03AtanDown ^ 2) = (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanDown) := pow_two q11EdgeS000G027082F03AtanDown
  have hBridge10 : (q11EdgeS000G027082F03AtanDown ^ 2) = N3.frac (80831336470106256241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3450633208031687503736377344342098720559779200199488121126549448405152918200079523113077918158097201 : Int) * (80831336470106256241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F03AtanP5 * (q11EdgeS000G027082F03AtanDown ^ 2)) = N3.frac (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F03AtanP5 * (q11EdgeS000G027082F03AtanDown ^ 2)) = q11EdgeS000G027082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F03AtanDown ^ 2) 5 q11EdgeS000G027082F03AtanP5 q11EdgeS000G027082F03AtanP6 q11EdgeS000G027082F03AtanP5_exact hBridge19
def q11EdgeS000G027082F03AtanSeries : QI := ⟨((1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Rat) / (45045 * 2 ^ 520)), ((1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082F03AtanShifted : QI := ⟨((1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Rat) / (45045 * 2 ^ 520)), ((1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082F03AtanPositive : QI := ⟨((4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G027082F03AtanValue : QI := ⟨((859059200813 : Rat) / 549755813888), ((429529600407 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d777d12680f6541a : q11EdgeS000G027082F03AtanSeries.lo = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ceb5de119f3a8cb5 : q11EdgeS000G027082F03AtanSeries.hi = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanSeries_exact : atser q11EdgeS000G027082F03AtanRatio = q11EdgeS000G027082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082F03AtanRatio q11EdgeS000G027082F03AtanDown q11EdgeS000G027082F03AtanUp q11EdgeS000G027082F03AtanH0 q11EdgeS000G027082F03AtanP6 q11EdgeS000G027082F03AtanSeries
    q11EdgeS000G027082F03AtanDown_exact q11EdgeS000G027082F03AtanUp_exact q11EdgeS000G027082F03AtanH0_exact q11EdgeS000G027082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03AtanDown = N3.frac (8990624921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082F03AtanUp = N3.frac (4495312461) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082F03AtanH0 = N3.frac (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff0c7ce48be8412c
  have hBridge7 : q11EdgeS000G027082F03AtanP6 = N3.frac (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0dd77003fb143332
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8990624921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8990624921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8990624921 : Int) * (8947296419407538270538992657392032594801023133657527144165313914799414835748988480205817505069329500778680590696282724711093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (80441786163899481630369107487784823113662373621758877421566631026183689738501977530680338070254357642461294624213000206849335250948653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanH0) = N3.frac (80441786163899481630369107487784823113662373621758877421566631026183689738501977530680338070254357642461294624213000206849335250948653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8990624921 : Int) * (278919293873331490350164717422434933379091373308329906994151417972004880242521169707628463995991345786519805522290881441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) = N3.frac (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) / (13 : Rat)) = N3.frac (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((80441786163899481630369107487784823113662373621758877421566631026183689738501977530680338070254357642461294624213000206849335250948653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanH0) - ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) / (13 : Rat))) = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((80441786163899481630369107487784823113662373621758877421566631026183689738501977530680338070254357642461294624213000206849335250948653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2507658754445296714436261924913066396539033641201985078711229939666594356642031352243474752211311037528613309388781819694510991161 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1264225979502939930171209515129176117744705677085787107014570622750501913128461265747899486732602969131917029577765680340709782225504222270314459481175578124929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanH0) + ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) / (13 : Rat))) = N3.frac (1264225979502939930171209515129176117744705677085787107014570622750501913128461265747899486732602969131917029577765680340709782225504222270314459481175578124929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4495312461 : Int) * 1099511627776 - (8990624921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082F03AtanUp - q11EdgeS000G027082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1264225979502939930171209515129176117744705677085787107014570622750501913128461265747899486732602969131917029577765680340709782225504222270314459481175578124929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanH0) + ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F03AtanUp - q11EdgeS000G027082F03AtanDown)) = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082F03AtanSeries.lo = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d777d12680f6541a
  have hBridge52 : q11EdgeS000G027082F03AtanSeries.hi = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ceb5de119f3a8cb5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanH0) - ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) / (13 : Rat))) = q11EdgeS000G027082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanH0) + ((q11EdgeS000G027082F03AtanDown * q11EdgeS000G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F03AtanUp - q11EdgeS000G027082F03AtanDown)) = q11EdgeS000G027082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e23933dbcea096f7 : q11EdgeS000G027082F03AtanShifted.lo = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2fc6b41052374e7 : q11EdgeS000G027082F03AtanShifted.hi = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanShifted_exact : atanS q11EdgeS000G027082F03AtanReduced = q11EdgeS000G027082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082F03AtanReduced q11EdgeS000G027082F03AtanRatio q11EdgeS000G027082F03AtanIndex q11EdgeS000G027082F03AtanSeries q11EdgeS000G027082F03AtanShifted
    q11EdgeS000G027082F03AtanIndex_exact q11EdgeS000G027082F03AtanRatio_exact q11EdgeS000G027082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03AtanSeries.lo = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d777d12680f6541a
  have hBridge5 : q11EdgeS000G027082F03AtanSeries.hi = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ceb5de119f3a8cb5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082F03AtanSeries.lo) = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082F03AtanSeries.hi) = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082F03AtanShifted.lo = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23933dbcea096f7
  have hBridge17 : q11EdgeS000G027082F03AtanShifted.hi = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2fc6b41052374e7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082F03AtanSeries.lo) = q11EdgeS000G027082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082F03AtanSeries.hi) = q11EdgeS000G027082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8d23981dc4f97a8b : q11EdgeS000G027082F03AtanPositive.lo = N3.frac (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7afdd58e0ed9d5dc : q11EdgeS000G027082F03AtanPositive.hi = N3.frac (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F03AtanPositive_exact : atanP q11EdgeS000G027082F03AtanMagnitude = q11EdgeS000G027082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082F03AtanMagnitude q11EdgeS000G027082F03AtanReduced q11EdgeS000G027082F03AtanShifted q11EdgeS000G027082F03AtanPositive
    q11EdgeS000G027082F03AtanReduced_exact q11EdgeS000G027082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03AtanMagnitude = N3.frac (615405282206021187823) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (1 : Int) * 5032123287500000000 < (615405282206021187823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610373158918521187822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082F03AtanShifted.lo = N3.frac (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23933dbcea096f7
  have hBridge24 : q11EdgeS000G027082F03AtanShifted.hi = N3.frac (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2fc6b41052374e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1264225979643559093620193385191760164960738853328232710350914248240952638374786135723035829090922157544412025418660084453073543553829676334788000292797419102849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F03AtanShifted.hi) = N3.frac (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1264225979502939930171209497751100949438799446042491967367020494734998779598704670279076004843104077602639758530485647516324292152213988206056448998214409379199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F03AtanShifted.lo) = N3.frac (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082F03AtanPositive.lo = N3.frac (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d23981dc4f97a8b
  have hBridge46 : q11EdgeS000G027082F03AtanPositive.hi = N3.frac (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7afdd58e0ed9d5dc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F03AtanShifted.hi) = q11EdgeS000G027082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F03AtanShifted.lo) = q11EdgeS000G027082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082F03AtanValue_exact : atanI q11EdgeS000G027082F03AtanArgument = q11EdgeS000G027082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082F03AtanArgument q11EdgeS000G027082F03AtanMagnitude q11EdgeS000G027082F03AtanPositive q11EdgeS000G027082F03AtanValue
    q11EdgeS000G027082F03AtanMagnitude_exact q11EdgeS000G027082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03AtanArgument = N3.frac (615405282206021187823) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (0 : Int) * 5032123287500000000 ≤ (615405282206021187823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615405282206021187823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F03AtanPositive.lo = N3.frac (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d23981dc4f97a8b
  have hBridge10 : q11EdgeS000G027082F03AtanPositive.hi = N3.frac (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7afdd58e0ed9d5dc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718118401626 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 523721119484322125700597765385148866424897494881723219161407655781810486061757132674559194945562235884086192914863349799230373233861843415987325527013341120112748749737951232 rfl
  have hInt13 : (4608161398753707527061713450129206092048103915590030775323609889249605358358173199942287064992192242377863395110255965781973486990837302024864281611818008758528507841692874307 : Int) * 1099511627776 < ((1718118401626 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2425276479169312084994284832486835209807075324398473849684089537735996451119214173819778831230844819293147620815655518172973453188326307185756344978255497279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G027082F03AtanPositive.lo) = N3.frac (1718118401626) 1099511627776 := root129_rdn_cert (1718118401626 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718118401628 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 523721135696608240161111204111884075171186608525954215353878709705654304532116065297596678111326127641521439717575136139993880383123302977196393460776036025878453218101428223 rfl
  have hInt17 : (4608161398756389624767975007020497090546073327650239937781336330370579743413553362786782682019249634919966666869711884819012862911479941685784175852544500691874178403691874749 : Int) * 1099511627776 ≤ (1718118401628 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2425276462957025970533771393760100001060786210754242853491618483812152632648855241196741348065080927535712374012943731832209946039064847624547277044492802374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G027082F03AtanPositive.hi) = N3.frac (1718118401628) 1099511627776 := root129_rup_cert (1718118401628 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082F03AtanValue.lo = N3.frac (859059200813) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G027082F03AtanValue.hi = N3.frac (429529600407) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718118401626 : Int) * 549755813888 = (859059200813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082F03AtanPositive.lo) = q11EdgeS000G027082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718118401628 : Int) * 274877906944 = (429529600407 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082F03AtanPositive.hi) = q11EdgeS000G027082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082F03 : EV := ⟨⟨((1280165199493 : Rat) / 274877906944), ((5120660797979 : Rat) / 1099511627776)⟩, ⟨((3905195658199 : Rat) / 2199023255552), ((3905195658201 : Rat) / 2199023255552)⟩, ⟨((859059200813 : Rat) / 549755813888), ((429529600407 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G027082F03AtU_exact : edge q11EdgeS000G027082F03U q11EdgeS000G027082Y = q11EdgeS000G027082F03 := by
  refine q11Edge082_exact q11EdgeS000G027082F03U q11EdgeS000G027082Y q11EdgeS000G027082F03LogArgument q11EdgeS000G027082F03AtanArgument q11EdgeS000G027082F03LogValue q11EdgeS000G027082F03AtanValue q11EdgeS000G027082F03
    q11EdgeS000G027082F03LogArgument_exact q11EdgeS000G027082F03AtanArgument_exact q11EdgeS000G027082F03LogValue_exact q11EdgeS000G027082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F03U = N3.frac (1846215846618063563469) (312639066994466405000) := rfl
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
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (1846215846618063563469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846215846618063563469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082F03LogValue.lo = N3.frac (3905195658199) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082F03LogValue.hi = N3.frac (3905195658201) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905195658199 : Int) * (2199023255552 : Int) = (3905195658199 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) = N3.frac (3905195658199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905195658201 : Int) * (2199023255552 : Int) = (3905195658201 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) = N3.frac (3905195658201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082F03AtanValue.lo = N3.frac (859059200813) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G027082F03AtanValue.hi = N3.frac (429529600407) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905195658199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706172402647 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706172402647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1846215846618063563469 : Int) * (1706172402647 : Int) * (687500578914911345892193730560000 : Int) = (3149962526829306739434470308102443 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) - (1 : Rat))) = N3.frac (3149962526829306739434470308102443) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (859059200813 : Int) * (1074219654554548977956552704 : Int) = (81054221432854429363828125 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.lo) = N3.frac (81054221432854429363828125) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3149962526829306739434470308102443 : Int) * 1074219654554548977956552704 + (81054221432854429363828125 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (3201837228546333574227320308102443 : Int) * 687500578914911345892193730560000 * 1074219654554548977956552704 := rfl
  have hBridge57 : ((q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.lo)) = N3.frac (3201837228546333574227320308102443) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905195658201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706172402649 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706172402649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1846215846618063563469 : Int) * (1706172402649 : Int) * (687500578914911345892193730560000 : Int) = (3149962526832999171127706435229381 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) - (1 : Rat))) = N3.frac (3149962526832999171127706435229381) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (429529600407 : Int) * (537109827277274488978276352 : Int) = (40527110716474390837734375 : Int) * 62527813398893281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.hi) = N3.frac (40527110716474390837734375) (537109827277274488978276352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3149962526832999171127706435229381 : Int) * 537109827277274488978276352 + (40527110716474390837734375 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (3201837228550086391400006435229381 : Int) * 687500578914911345892193730560000 * 537109827277274488978276352 := rfl
  have hBridge77 : ((q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.hi)) = N3.frac (3201837228550086391400006435229381) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5120660797972 : Int) * 687500578914911345892193730560000 ≤ (3201837228546333574227320308102443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133872089403820797273782267936768 rfl
  have hInt80 : (3201837228546333574227320308102443 : Int) * 1099511627776 < ((5120660797972 : Int)+1) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553628489511090548618411462623231 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.lo))) = N3.frac (5120660797972) 1099511627776 := root129_rdn_cert (5120660797972 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5120660797979 : Int)-1) * 687500578914911345892193730560000 < (3201837228550086391400006435229381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135134734200202445593490443206655 rfl
  have hInt84 : (3201837228550086391400006435229381 : Int) * 1099511627776 ≤ (5120660797979 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552365844714708900298703287353344 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.hi))) = N3.frac (5120660797979) 1099511627776 := root129_rup_cert (5120660797979 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082F03.g.lo = N3.frac (1280165199493) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5120660797972 : Int) * 274877906944 = (1280165199493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.lo))) = q11EdgeS000G027082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082F03.g.hi = N3.frac (5120660797979) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5120660797979 : Int) * 1099511627776 = (5120660797979 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F03AtanValue.hi))) = q11EdgeS000G027082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082F03.l.lo = N3.frac (3905195658199) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905195658199 : Int) * 2199023255552 = (3905195658199 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.lo) = q11EdgeS000G027082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082F03.l.hi = N3.frac (3905195658201) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905195658201 : Int) * 2199023255552 = (3905195658201 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F03LogValue.hi) = q11EdgeS000G027082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082F03.a.lo = N3.frac (859059200813) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859059200813 : Int) * 549755813888 = (859059200813 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G027082F03AtanValue.lo = q11EdgeS000G027082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082F03.a.hi = N3.frac (429529600407) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429529600407 : Int) * 274877906944 = (429529600407 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G027082F03AtanValue.hi = q11EdgeS000G027082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082F03_exact : edge (q11EdgeS000G027082X + frequencyEdge 3) q11EdgeS000G027082Y = q11EdgeS000G027082F03 := by
  rw [q11EdgeS000G027082F03U_exact]
  exact q11EdgeS000G027082F03AtU_exact

end Li2Lean.P0.Q11Data
end
