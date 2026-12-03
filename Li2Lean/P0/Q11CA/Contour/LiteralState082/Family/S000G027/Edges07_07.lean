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
def q11EdgeS000G027082P07U : Rat := ((50032520221082055043 : Rat) / 39079883374308300625)
def q11EdgeS000G027082P07LogArgument : Rat := ((2506814023157756577988931938286081731849 : Rat) / 1527237284549538328814357666775375390625)
def q11EdgeS000G027082P07AtanArgument : Rat := ((50032520221082055043 : Rat) / 1887046232812500000)
theorem q11EdgeS000G027082P07U_exact : q11EdgeS000G027082X - pinnedEdge 7 = q11EdgeS000G027082P07U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (36 : Int) * 312639066994466405000) * (39079883374308300625 : Int) = (50032520221082055043 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 7) = N3.frac (50032520221082055043) (39079883374308300625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P07U = N3.frac (50032520221082055043) (39079883374308300625) := rfl
  have hInt9 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50032520221082055043 : Int) * 39079883374308300625 = (50032520221082055043 : Int) * 39079883374308300625 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 7) = q11EdgeS000G027082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P07LogArgument_exact : q11EdgeS000G027082P07U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P07LogArgument := by
  have hBridge1 : q11EdgeS000G027082P07U = N3.frac (50032520221082055043) (39079883374308300625) := rfl
  have hInt2 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50032520221082055043 : Int) * (50032520221082055043 : Int) * (1527237284549538328814357666775375390625 : Int) = (2503253079672984730037271782036081731849 : Int) * 39079883374308300625 * 39079883374308300625 := rfl
  have hBridge6 : (q11EdgeS000G027082P07U * q11EdgeS000G027082P07U) = N3.frac (2503253079672984730037271782036081731849) (1527237284549538328814357666775375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07U ^ 2) = (q11EdgeS000G027082P07U * q11EdgeS000G027082P07U) := pow_two q11EdgeS000G027082P07U
  have hBridge8 : (q11EdgeS000G027082P07U ^ 2) = N3.frac (2503253079672984730037271782036081731849) (1527237284549538328814357666775375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2503253079672984730037271782036081731849 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 1527237284549538328814357666775375390625) * (1527237284549538328814357666775375390625 : Int) = (2506814023157756577988931938286081731849 : Int) * 1527237284549538328814357666775375390625 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P07U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P07LogArgument = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := rfl
  have hInt23 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2506814023157756577988931938286081731849 : Int) * 1527237284549538328814357666775375390625 = (2506814023157756577988931938286081731849 : Int) * 1527237284549538328814357666775375390625 := rfl
  have hBridge26 : ((q11EdgeS000G027082P07U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P07AtanArgument_exact : q11EdgeS000G027082P07U / q11EdgeS000G027082Y = q11EdgeS000G027082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P07U = N3.frac (50032520221082055043) (39079883374308300625) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887046232812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50032520221082055043 : Int) * 62527813398893281 * (1887046232812500000 : Int) = (50032520221082055043 : Int) * 39079883374308300625 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P07U / q11EdgeS000G027082Y) = N3.frac (50032520221082055043) (1887046232812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P07AtanArgument = N3.frac (50032520221082055043) (1887046232812500000) := rfl
  have hInt10 : (1887046232812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1887046232812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50032520221082055043 : Int) * 1887046232812500000 = (50032520221082055043 : Int) * 1887046232812500000 := rfl
  have hBridge13 : (q11EdgeS000G027082P07U / q11EdgeS000G027082Y) = q11EdgeS000G027082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P07LogK : Int := 1
def q11EdgeS000G027082P07LogDown : Rat := ((225592905161 : Rat) / 274877906944)
def q11EdgeS000G027082P07LogUp : Rat := ((902371620645 : Rat) / 1099511627776)
def q11EdgeS000G027082P07LogY : Rat := ((-49285001783 : Rat) / 500470812105)
theorem q11EdgeS000G027082P07LogK_exact : logRed q11EdgeS000G027082P07LogArgument = q11EdgeS000G027082P07LogK := by
  have hBridge1 : q11EdgeS000G027082P07LogArgument = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := rfl
  have hInt2 : (1527237284549538328814357666775375390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (537837248500940982089361504909779876899 : Int) * 2506814023157756577988931938286081731849 + (-882808434785177019369067136597462364666 : Int) * 1527237284549538328814357666775375390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P07LogArgument.num = (2506814023157756577988931938286081731849 : Int) ∧ q11EdgeS000G027082P07LogArgument.den = (1527237284549538328814357666775375390625 : Nat) := N3.canonical hInt2 (537837248500940982089361504909779876899) (-882808434785177019369067136597462364666) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2506814023157756577988931938286081731849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2506814023157756577988931938286081731849 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2506814023157756577988931938286081731849 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1527237284549538328814357666775375390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1527237284549538328814357666775375390625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1527237284549538328814357666775375390625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2506814023157756577988931938286081731849 : Int) * 1 * (1527237284549538328814357666775375390625 : Int) = (2506814023157756577988931938286081731849 : Int) * 1527237284549538328814357666775375390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P07LogArgument / pow2z (0 : Int)) = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (1527237284549538328814357666775375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527237284549538328814357666775375390624 rfl
  have hInt41 : (4 : Int) * 1527237284549538328814357666775375390625 < (2506814023157756577988931938286081731849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1411492931275116418709365147756743633046 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2506814023157756577988931938286081731849 : Int) - (Nat.log2 1527237284549538328814357666775375390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G027082P07LogDown_exact : rdn (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK) = q11EdgeS000G027082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogArgument = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := rfl
  have hInt10 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3054474569099076657628715333550750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506814023157756577988931938286081731849 : Int) * 1 * (3054474569099076657628715333550750781250 : Int) = (2506814023157756577988931938286081731849 : Int) * 1527237284549538328814357666775375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK) = N3.frac (2506814023157756577988931938286081731849) (3054474569099076657628715333550750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3054474569099076657628715333550750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902371620644 : Int) * 3054474569099076657628715333550750781250 ≤ (2506814023157756577988931938286081731849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70928156567466408680491050759504112824 rfl
  have hInt18 : (2506814023157756577988931938286081731849 : Int) * 1099511627776 < ((902371620644 : Int)+1) * 3054474569099076657628715333550750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2983546412531610248948224282791246668425 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK)) = N3.frac (902371620644) 1099511627776 := root129_rdn_cert (902371620644 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P07LogDown = N3.frac (225592905161) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902371620644 : Int) * 274877906944 = (225592905161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK)) = q11EdgeS000G027082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P07LogUp_exact : rup (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK) = q11EdgeS000G027082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogArgument = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := rfl
  have hInt10 : (1527237284549538328814357666775375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3054474569099076657628715333550750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506814023157756577988931938286081731849 : Int) * 1 * (3054474569099076657628715333550750781250 : Int) = (2506814023157756577988931938286081731849 : Int) * 1527237284549538328814357666775375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK) = N3.frac (2506814023157756577988931938286081731849) (3054474569099076657628715333550750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3054474569099076657628715333550750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902371620645 : Int)-1) * 3054474569099076657628715333550750781250 < (2506814023157756577988931938286081731849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70928156567466408680491050759504112823 rfl
  have hInt18 : (2506814023157756577988931938286081731849 : Int) * 1099511627776 ≤ (902371620645 : Int) * 3054474569099076657628715333550750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2983546412531610248948224282791246668426 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK)) = N3.frac (902371620645) 1099511627776 := root129_rup_cert (902371620645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P07LogUp = N3.frac (902371620645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902371620645 : Int) * 1099511627776 = (902371620645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P07LogArgument / pow2z q11EdgeS000G027082P07LogK)) = q11EdgeS000G027082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P07LogY_exact : logCoordinate q11EdgeS000G027082P07LogDown = q11EdgeS000G027082P07LogY := by
  have hBridge1 : q11EdgeS000G027082P07LogDown = N3.frac (225592905161) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225592905161 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49285001783 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P07LogDown - (1 : Rat)) = N3.frac (-49285001783) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225592905161 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500470812105 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P07LogDown + (1 : Rat)) = N3.frac (500470812105) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49285001783 : Int) * 274877906944 * (500470812105 : Int) = (-49285001783 : Int) * 274877906944 * (500470812105 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P07LogDown - (1 : Rat)) / (q11EdgeS000G027082P07LogDown + (1 : Rat))) = N3.frac (-49285001783) (500470812105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P07LogDown = ((q11EdgeS000G027082P07LogDown - (1 : Rat)) / (q11EdgeS000G027082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P07LogDown = N3.frac (-49285001783) (500470812105) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt23 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49285001783 : Int) * 500470812105 = (-49285001783 : Int) * 500470812105 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P07LogDown = q11EdgeS000G027082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P07LogH0 : Rat := ((25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156 : Rat) / 25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375)
def q11EdgeS000G027082P07LogH1 : Rat := ((33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829 : Rat) / 101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375)
def q11EdgeS000G027082P07LogH2 : Rat := ((81225554022497647711274483794277806608344076244171376301219462801861536 : Rat) / 403312790414198605121196585903797206142130263754157249033135551563109375)
def q11EdgeS000G027082P07LogH3 : Rat := ((231779867103142948649883445855074147140350518749 : Rat) / 1610217294771487494696261606839065340824313799375)
def q11EdgeS000G027082P07LogH4 : Rat := ((102853424965413821424188 : Rat) / 918393790486473453280425)
def q11EdgeS000G027082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P07LogP1 : Rat := ((2429011400750313179089 : Rat) / 250471033769038214531025)
def q11EdgeS000G027082P07LogP2 : Rat := ((5900096384974998531717815095914641786869921 : Rat) / 62735738757330681611542660006716831460687550625)
def q11EdgeS000G027082P07LogP3 : Rat := ((14331401384629980224067942013185059372096198761388414004020281969 : Rat) / 15713485340812932667059607243005085953589490795616516196096190320640625)
def q11EdgeS000G027082P07LogP4 : Rat := ((34811137351995046079737802448425077648341097340033050514274675788803591990994574546241 : Rat) / 3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625)
def q11EdgeS000G027082P07LogP5 : Rat := ((84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449 : Rat) / 985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625)
def q11EdgeS000G027082P07LogP6 : Rat := ((205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961 : Rat) / 246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625)
theorem q11EdgeS000G027082P07LogH6_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 6 0 = q11EdgeS000G027082P07LogH6 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P07LogH5_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 5 1 = q11EdgeS000G027082P07LogH5 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429011400750313179089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250471033769038214531025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH6)) = q11EdgeS000G027082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 5 0 q11EdgeS000G027082P07LogH6 q11EdgeS000G027082P07LogH5 q11EdgeS000G027082P07LogH6_exact hBridge32
theorem q11EdgeS000G027082P07LogH4_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 4 2 = q11EdgeS000G027082P07LogH4 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH4 = N3.frac (102853424965413821424188) (918393790486473453280425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2755181371459420359841275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429011400750313179089 : Int) * (1 : Int) * (2755181371459420359841275 : Int) = (2429011400750313179089 : Int) * 250471033769038214531025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH5) = N3.frac (2429011400750313179089) (2755181371459420359841275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2755181371459420359841275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (918393790486473453280425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2755181371459420359841275 + (2429011400750313179089 : Int) * 9) * (918393790486473453280425 : Int) = (102853424965413821424188 : Int) * 9 * 2755181371459420359841275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH5)) = N3.frac (102853424965413821424188) (918393790486473453280425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (918393790486473453280425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (918393790486473453280425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102853424965413821424188 : Int) * 918393790486473453280425 = (102853424965413821424188 : Int) * 918393790486473453280425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH5)) = q11EdgeS000G027082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 4 1 q11EdgeS000G027082P07LogH5 q11EdgeS000G027082P07LogH4 q11EdgeS000G027082P07LogH5_exact hBridge32
theorem q11EdgeS000G027082P07LogH3_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 3 3 = q11EdgeS000G027082P07LogH3 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH3 = N3.frac (231779867103142948649883445855074147140350518749) (1610217294771487494696261606839065340824313799375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P07LogH4 = N3.frac (102853424965413821424188) (918393790486473453280425) := rfl
  have hInt19 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (918393790486473453280425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230031042110212499242323086691295048689187685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429011400750313179089 : Int) * (102853424965413821424188 : Int) * (230031042110212499242323086691295048689187685625 : Int) = (249832141847207058222908451968442635880404732 : Int) * 250471033769038214531025 * 918393790486473453280425 := rfl
  have hBridge23 : ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH4) = N3.frac (249832141847207058222908451968442635880404732) (230031042110212499242323086691295048689187685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230031042110212499242323086691295048689187685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1610217294771487494696261606839065340824313799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230031042110212499242323086691295048689187685625 + (249832141847207058222908451968442635880404732 : Int) * 7) * (1610217294771487494696261606839065340824313799375 : Int) = (231779867103142948649883445855074147140350518749 : Int) * 7 * 230031042110212499242323086691295048689187685625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH4)) = N3.frac (231779867103142948649883445855074147140350518749) (1610217294771487494696261606839065340824313799375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1610217294771487494696261606839065340824313799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1610217294771487494696261606839065340824313799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231779867103142948649883445855074147140350518749 : Int) * 1610217294771487494696261606839065340824313799375 = (231779867103142948649883445855074147140350518749 : Int) * 1610217294771487494696261606839065340824313799375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH4)) = q11EdgeS000G027082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 3 2 q11EdgeS000G027082P07LogH4 q11EdgeS000G027082P07LogH3 q11EdgeS000G027082P07LogH4_exact hBridge32
theorem q11EdgeS000G027082P07LogH2_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 2 4 = q11EdgeS000G027082P07LogH2 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH2 = N3.frac (81225554022497647711274483794277806608344076244171376301219462801861536) (403312790414198605121196585903797206142130263754157249033135551563109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P07LogH3 = N3.frac (231779867103142948649883445855074147140350518749) (1610217294771487494696261606839065340824313799375) := rfl
  have hInt19 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1610217294771487494696261606839065340824313799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429011400750313179089 : Int) * (231779867103142948649883445855074147140350518749 : Int) * (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) = (562995939657926687035166613518365379918023493339926494592352489239661 : Int) * 250471033769038214531025 * 1610217294771487494696261606839065340824313799375 := rfl
  have hBridge23 : ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH3) = N3.frac (562995939657926687035166613518365379918023493339926494592352489239661) (403312790414198605121196585903797206142130263754157249033135551563109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 403312790414198605121196585903797206142130263754157249033135551563109375 + (562995939657926687035166613518365379918023493339926494592352489239661 : Int) * 5) * (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) = (81225554022497647711274483794277806608344076244171376301219462801861536 : Int) * 5 * 403312790414198605121196585903797206142130263754157249033135551563109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH3)) = N3.frac (81225554022497647711274483794277806608344076244171376301219462801861536) (403312790414198605121196585903797206142130263754157249033135551563109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81225554022497647711274483794277806608344076244171376301219462801861536 : Int) * 403312790414198605121196585903797206142130263754157249033135551563109375 = (81225554022497647711274483794277806608344076244171376301219462801861536 : Int) * 403312790414198605121196585903797206142130263754157249033135551563109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH3)) = q11EdgeS000G027082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 2 3 q11EdgeS000G027082P07LogH3 q11EdgeS000G027082P07LogH2 q11EdgeS000G027082P07LogH3_exact hBridge32
theorem q11EdgeS000G027082P07LogH1_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 1 5 = q11EdgeS000G027082P07LogH1 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH1 = N3.frac (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829) (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P07LogH2 = N3.frac (81225554022497647711274483794277806608344076244171376301219462801861536) (403312790414198605121196585903797206142130263754157249033135551563109375) := rfl
  have hInt19 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403312790414198605121196585903797206142130263754157249033135551563109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429011400750313179089 : Int) * (81225554022497647711274483794277806608344076244171376301219462801861536 : Int) * (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) = (197297796752907246425755151547686769742235088462706033150077137406702101367855908383348620704 : Int) * 250471033769038214531025 * 403312790414198605121196585903797206142130263754157249033135551563109375 := rfl
  have hBridge23 : ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH2) = N3.frac (197297796752907246425755151547686769742235088462706033150077137406702101367855908383348620704) (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 + (197297796752907246425755151547686769742235088462706033150077137406702101367855908383348620704 : Int) * 3) * (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) = (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829 : Int) * 3 * 101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH2)) = N3.frac (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829) (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829 : Int) * 101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 = (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829 : Int) * 101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH2)) = q11EdgeS000G027082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 1 4 q11EdgeS000G027082P07LogH2 q11EdgeS000G027082P07LogH1 q11EdgeS000G027082P07LogH2_exact hBridge32
theorem q11EdgeS000G027082P07LogH0_exact : hsum (q11EdgeS000G027082P07LogY ^ 2) 0 6 = q11EdgeS000G027082P07LogH0 := by
  have hBridge1 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt2 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge6 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge8 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P07LogH0 = N3.frac (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156) (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P07LogH1 = N3.frac (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829) (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375) := rfl
  have hInt19 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429011400750313179089 : Int) * (33870021645859497489601084858478825134999071169250647297896231140968006904719097010202150573829 : Int) * (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) = (82270668721452605817430500248859057610107791803152024432031759014401884615852667405006828442601353314194302593461781 : Int) * 250471033769038214531025 * 101018171547319770729525989120793415095770508242363823794238462010683914410053723305456405859375 := rfl
  have hBridge23 : ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH1) = N3.frac (82270668721452605817430500248859057610107791803152024432031759014401884615852667405006828442601353314194302593461781) (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 + (82270668721452605817430500248859057610107791803152024432031759014401884615852667405006828442601353314194302593461781 : Int) * 1) * (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) = (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156 : Int) * 1 * 25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH1)) = N3.frac (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156) (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156 : Int) * 25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 = (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156 : Int) * 25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P07LogY ^ 2) * q11EdgeS000G027082P07LogH1)) = q11EdgeS000G027082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 0 5 q11EdgeS000G027082P07LogH1 q11EdgeS000G027082P07LogH0 q11EdgeS000G027082P07LogH1_exact hBridge32
theorem q11EdgeS000G027082P07LogP0_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P07LogP0 := by
  have hBridge1 : q11EdgeS000G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P07LogP1_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P07LogP1 := by
  have hBridge1 : q11EdgeS000G027082P07LogP1 = N3.frac (2429011400750313179089) (250471033769038214531025) := rfl
  have hBridge2 : q11EdgeS000G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt4 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge8 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge10 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2429011400750313179089 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 1 * 250471033769038214531025 := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogP0 * (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2429011400750313179089 : Int) * 250471033769038214531025 = (2429011400750313179089 : Int) * 250471033769038214531025 := rfl
  have hBridge19 : (q11EdgeS000G027082P07LogP0 * (q11EdgeS000G027082P07LogY ^ 2)) = q11EdgeS000G027082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 0 q11EdgeS000G027082P07LogP0 q11EdgeS000G027082P07LogP1 q11EdgeS000G027082P07LogP0_exact hBridge19
theorem q11EdgeS000G027082P07LogP2_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P07LogP2 := by
  have hBridge1 : q11EdgeS000G027082P07LogP2 = N3.frac (5900096384974998531717815095914641786869921) (62735738757330681611542660006716831460687550625) := rfl
  have hBridge2 : q11EdgeS000G027082P07LogP1 = N3.frac (2429011400750313179089) (250471033769038214531025) := rfl
  have hBridge3 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt4 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge8 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge10 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge9.trans hBridge8
  have hInt11 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62735738757330681611542660006716831460687550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2429011400750313179089 : Int) * (2429011400750313179089 : Int) * (62735738757330681611542660006716831460687550625 : Int) = (5900096384974998531717815095914641786869921 : Int) * 250471033769038214531025 * 250471033769038214531025 := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogP1 * (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (5900096384974998531717815095914641786869921) (62735738757330681611542660006716831460687550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62735738757330681611542660006716831460687550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62735738757330681611542660006716831460687550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5900096384974998531717815095914641786869921 : Int) * 62735738757330681611542660006716831460687550625 = (5900096384974998531717815095914641786869921 : Int) * 62735738757330681611542660006716831460687550625 := rfl
  have hBridge19 : (q11EdgeS000G027082P07LogP1 * (q11EdgeS000G027082P07LogY ^ 2)) = q11EdgeS000G027082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 1 q11EdgeS000G027082P07LogP1 q11EdgeS000G027082P07LogP2 q11EdgeS000G027082P07LogP1_exact hBridge19
theorem q11EdgeS000G027082P07LogP3_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P07LogP3 := by
  have hBridge1 : q11EdgeS000G027082P07LogP3 = N3.frac (14331401384629980224067942013185059372096198761388414004020281969) (15713485340812932667059607243005085953589490795616516196096190320640625) := rfl
  have hBridge2 : q11EdgeS000G027082P07LogP2 = N3.frac (5900096384974998531717815095914641786869921) (62735738757330681611542660006716831460687550625) := rfl
  have hBridge3 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt4 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge8 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge10 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge9.trans hBridge8
  have hInt11 : (62735738757330681611542660006716831460687550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15713485340812932667059607243005085953589490795616516196096190320640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5900096384974998531717815095914641786869921 : Int) * (2429011400750313179089 : Int) * (15713485340812932667059607243005085953589490795616516196096190320640625 : Int) = (14331401384629980224067942013185059372096198761388414004020281969 : Int) * 62735738757330681611542660006716831460687550625 * 250471033769038214531025 := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogP2 * (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (14331401384629980224067942013185059372096198761388414004020281969) (15713485340812932667059607243005085953589490795616516196096190320640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15713485340812932667059607243005085953589490795616516196096190320640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15713485340812932667059607243005085953589490795616516196096190320640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14331401384629980224067942013185059372096198761388414004020281969 : Int) * 15713485340812932667059607243005085953589490795616516196096190320640625 = (14331401384629980224067942013185059372096198761388414004020281969 : Int) * 15713485340812932667059607243005085953589490795616516196096190320640625 := rfl
  have hBridge19 : (q11EdgeS000G027082P07LogP2 * (q11EdgeS000G027082P07LogY ^ 2)) = q11EdgeS000G027082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 2 q11EdgeS000G027082P07LogP2 q11EdgeS000G027082P07LogP3 q11EdgeS000G027082P07LogP2_exact hBridge19
theorem q11EdgeS000G027082P07LogP4_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P07LogP4 := by
  have hBridge1 : q11EdgeS000G027082P07LogP4 = N3.frac (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241) (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625) := rfl
  have hBridge2 : q11EdgeS000G027082P07LogP3 = N3.frac (14331401384629980224067942013185059372096198761388414004020281969) (15713485340812932667059607243005085953589490795616516196096190320640625) := rfl
  have hBridge3 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt4 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge8 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge10 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge9.trans hBridge8
  have hInt11 : (15713485340812932667059607243005085953589490795616516196096190320640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14331401384629980224067942013185059372096198761388414004020281969 : Int) * (2429011400750313179089 : Int) * (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 : Int) = (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241 : Int) * 15713485340812932667059607243005085953589490795616516196096190320640625 * 250471033769038214531025 := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogP3 * (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241) (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241 : Int) * 3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 = (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241 : Int) * 3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 := rfl
  have hBridge19 : (q11EdgeS000G027082P07LogP3 * (q11EdgeS000G027082P07LogY ^ 2)) = q11EdgeS000G027082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 3 q11EdgeS000G027082P07LogP3 q11EdgeS000G027082P07LogP4 q11EdgeS000G027082P07LogP3_exact hBridge19
theorem q11EdgeS000G027082P07LogP5_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P07LogP5 := by
  have hBridge1 : q11EdgeS000G027082P07LogP5 = N3.frac (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449) (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625) := rfl
  have hBridge2 : q11EdgeS000G027082P07LogP4 = N3.frac (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241) (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625) := rfl
  have hBridge3 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt4 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge8 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge10 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge9.trans hBridge8
  have hInt11 : (3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34811137351995046079737802448425077648341097340033050514274675788803591990994574546241 : Int) * (2429011400750313179089 : Int) * (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 : Int) = (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449 : Int) * 3935772917428043015436077498212730458276773048403785342632667351065607054937158050861937890625 * 250471033769038214531025 := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogP4 * (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449) (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449 : Int) * 985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 = (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449 : Int) * 985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 := rfl
  have hBridge19 : (q11EdgeS000G027082P07LogP4 * (q11EdgeS000G027082P07LogY ^ 2)) = q11EdgeS000G027082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 4 q11EdgeS000G027082P07LogP4 q11EdgeS000G027082P07LogP5 q11EdgeS000G027082P07LogP4_exact hBridge19
theorem q11EdgeS000G027082P07LogP6_exact : (q11EdgeS000G027082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P07LogP6 := by
  have hBridge1 : q11EdgeS000G027082P07LogP6 = N3.frac (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961) (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625) := rfl
  have hBridge2 : q11EdgeS000G027082P07LogP5 = N3.frac (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449) (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625) := rfl
  have hBridge3 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hInt4 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge8 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge10 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge9.trans hBridge8
  have hInt11 : (985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84556649501081034805487667398839542796354184499008440808200049982003875673136520769554814434141084344754449 : Int) * (2429011400750313179089 : Int) * (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 : Int) = (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961 : Int) * 985797111308385414463134764028760264298196222525241370313669169733000919113315353537942019865274995569137912119140625 * 250471033769038214531025 := rfl
  have hBridge15 : (q11EdgeS000G027082P07LogP5 * (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961) (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961 : Int) * 246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 = (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961 : Int) * 246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 := rfl
  have hBridge19 : (q11EdgeS000G027082P07LogP5 * (q11EdgeS000G027082P07LogY ^ 2)) = q11EdgeS000G027082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07LogY ^ 2) 5 q11EdgeS000G027082P07LogP5 q11EdgeS000G027082P07LogP6 q11EdgeS000G027082P07LogP5_exact hBridge19
def q11EdgeS000G027082P07LogPositive : QI := ⟨((68108179415 : Rat) / 137438953472), ((544865435323 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P07LogPositive_exact : logPos q11EdgeS000G027082P07LogArgument q11EdgeS000G027082P07LogK = q11EdgeS000G027082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P07LogArgument q11EdgeS000G027082P07LogK q11EdgeS000G027082P07LogDown q11EdgeS000G027082P07LogUp q11EdgeS000G027082P07LogY q11EdgeS000G027082P07LogH0 q11EdgeS000G027082P07LogP6 q11EdgeS000G027082P07LogPositive
    q11EdgeS000G027082P07LogDown_exact q11EdgeS000G027082P07LogUp_exact q11EdgeS000G027082P07LogY_exact q11EdgeS000G027082P07LogH0_exact q11EdgeS000G027082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07LogDown = N3.frac (225592905161) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G027082P07LogUp = N3.frac (902371620645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P07LogY = N3.frac (-49285001783) (500470812105) := rfl
  have hBridge7 : q11EdgeS000G027082P07LogH0 = N3.frac (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156) (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375) := rfl
  have hBridge8 : q11EdgeS000G027082P07LogP6 = N3.frac (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961) (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225592905161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225592905160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500470812105 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500470812104 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49285001783 : Int) * 1 < (0 : Int) * 500470812105 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49285001782 rfl
  have hBridge16 : q11EdgeS000G027082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082P07LogY) = N3.frac (49285001783) (500470812105) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49285001783) (500470812105))
  have hInt18 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49285001783 : Int) * (25384396525636678243704556110320372507930477503284347195816207115494758808524280074878852004984659572922067380318071156 : Int) * (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) = (-1251070028026382692451176356422363103754577765389410439901792817827456474805274099089195594574662071939112109359022276030580871148 : Int) * 500470812105 * 25302125856915225637887125610071513450320369711481195171384175356480356923908427407473845176542058219607873077724609375 := rfl
  have hBridge22 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0) = N3.frac (-1251070028026382692451176356422363103754577765389410439901792817827456474805274099089195594574662071939112109359022276030580871148) (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1251070028026382692451176356422363103754577765389410439901792817827456474805274099089195594574662071939112109359022276030580871148 : Int) * (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) = (-2502140056052765384902352712844726207509155530778820879803585635654912949610548198178391189149324143878224218718044552061161742296 : Int) * 1 * 12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) = N3.frac (-2502140056052765384902352712844726207509155530778820879803585635654912949610548198178391189149324143878224218718044552061161742296) (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123573060699889390211154935175179587028909142185669519975637721470499335280951926263471860591084708612003540126032314930890963389928615742771802978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49285001783 : Int) * (205389065647374114366596743638300906692138553250730568509622202877902868856117307900615589919926592663095948435576999110266516961 : Int) * (123573060699889390211154935175179587028909142185669519975637721470499335280951926263471860591084708612003540126032314930890963389928615742771802978515625 : Int) = (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * 500470812105 * 246913621555942926693157338159409117593397604251020280338108093374680131149407595208137858585507746774501660078249759393909946247910400390625 := rfl
  have hBridge32 : ((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) = N3.frac (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463) (123573060699889390211154935175179587028909142185669519975637721470499335280951926263471860591084708612003540126032314930890963389928615742771802978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500470812105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49285001783 : Int) * (-49285001783 : Int) * (250471033769038214531025 : Int) = (2429011400750313179089 : Int) * 500470812105 * 500470812105 := rfl
  have hBridge37 : (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) = N3.frac (2429011400750313179089) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082P07LogY ^ 2) = (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogY) := pow_two q11EdgeS000G027082P07LogY
  have hBridge39 : (q11EdgeS000G027082P07LogY ^ 2) = N3.frac (2429011400750313179089) (250471033769038214531025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250471033769038214531025 - (2429011400750313179089 : Int) * 1) * (250471033769038214531025 : Int) = (248042022368287901351936 : Int) * 1 * 250471033769038214531025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2)) = N3.frac (248042022368287901351936) (250471033769038214531025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (123573060699889390211154935175179587028909142185669519975637721470499335280951926263471860591084708612003540126032314930890963389928615742771802978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250471033769038214531025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (122374677123358051205712055008174876458934755742349064069917105998420624387652482027687125047070506802965462592900155082149959929839618306867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (248042022368287901351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * 250471033769038214531025 * (122374677123358051205712055008174876458934755742349064069917105998420624387652482027687125047070506802965462592900155082149959929839618306867200000000000 : Int) = (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * 123573060699889390211154935175179587028909142185669519975637721470499335280951926263471860591084708612003540126032314930890963389928615742771802978515625 * (248042022368287901351936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))) = N3.frac (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463) (122374677123358051205712055008174876458934755742349064069917105998420624387652482027687125047070506802965462592900155082149959929839618306867200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (122374677123358051205712055008174876458934755742349064069917105998420624387652482027687125047070506802965462592900155082149959929839618306867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * (61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 : Int) = (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * 1 * 122374677123358051205712055008174876458934755742349064069917105998420624387652482027687125047070506802965462592900155082149959929839618306867200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2)))) = N3.frac (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463) (61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G027082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G027082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G027082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902371620645 : Int) * 274877906944 - (225592905161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G027082P07LogUp - q11EdgeS000G027082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902371620644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225592905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (902371620644 : Int) = (1 : Int) * 1099511627776 * (225592905161 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082P07LogUp - q11EdgeS000G027082P07LogDown) / q11EdgeS000G027082P07LogDown) = N3.frac (1) (902371620644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (942285013849856994283982823562946548733797619216087793338361716187838807784924111613190862862442902382834061965331194132554691459765060962877440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2502140056052765384902352712844726207509155530778820879803585635654912949610548198178391189149324143878224218718044552061161742296 : Int) * 61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 - (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * 12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375) * (942285013849856994283982823562946548733797619216087793338361716187838807784924111613190862862442902382834061965331194132554691459765060962877440000000000 : Int) = (-186190763925764640515709142194844277689917240952384810628921900129135015774102360718870230512282948348909169068433226176957516453307553933779366394824047 : Int) * 12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 * 61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) = N3.frac (-186190763925764640515709142194844277689917240952384810628921900129135015774102360718870230512282948348909169068433226176957516453307553933779366394824047) (942285013849856994283982823562946548733797619216087793338361716187838807784924111613190862862442902382834061965331194132554691459765060962877440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (942285013849856994283982823562946548733797619216087793338361716187838807784924111613190862862442902382834061965331194132554691459765060962877440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186190763925764640515709142194844277689917240952384810628921900129135015774102360718870230512282948348909169068433226176957516453307553933779366394824047 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 942285013849856994283982823562946548733797619216087793338361716187838807784924111613190862862442902382834061965331194132554691459765060962877440000000000) * (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 : Int) = (22800363120515271099349119930263478396616922514889591377607252621655835287267889290891991550180570218406022786818012413017560583654009431507828627625948686105901 : Int) * 942285013849856994283982823562946548733797619216087793338361716187838807784924111613190862862442902382834061965331194132554691459765060962877440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogK : Rat) * L2.lo)) = N3.frac (22800363120515271099349119930263478396616922514889591377607252621655835287267889290891991550180570218406022786818012413017560583654009431507828627625948686105901) (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2502140056052765384902352712844726207509155530778820879803585635654912949610548198178391189149324143878224218718044552061161742296 : Int) * 61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 + (10122600466639537275825766425855654093412565229045296515049333921493830622874556690338999336001178946629798536947488461783274702028084741463 : Int) * 12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375) * (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 : Int) = (-930953819627264322106683222233744220420004434031538518099336524982357481446601753678428470831102535846801663784385141910097669043423145364784506923934933 : Int) * 12662975475593282005132686410396633903608266001928838289858642897603452104188710355271875042051040972855342673860601039450146484375 * 61187338561679025602856027504087438229467377871174532034958552999210312193826241013843562523535253401482731296450077541074979964919809153433600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) = N3.frac (-930953819627264322106683222233744220420004434031538518099336524982357481446601753678428470831102535846801663784385141910097669043423145364784506923934933) (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902371620644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-930953819627264322106683222233744220420004434031538518099336524982357481446601753678428470831102535846801663784385141910097669043423145364784506923934933 : Int) * 902371620644 + (1 : Int) * 4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000) * (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 : Int) = (-930953819622043163815061795762446601961769825039108215487475433778432799234619401336265952854624848375357710593232848739879639392798314807395706923934933 : Int) * 4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 * 902371620644 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogUp - q11EdgeS000G027082P07LogDown) / q11EdgeS000G027082P07LogDown)) = N3.frac (-930953819622043163815061795762446601961769825039108215487475433778432799234619401336265952854624848375357710593232848739879639392798314807395706923934933) (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-930953819622043163815061795762446601961769825039108215487475433778432799234619401336265952854624848375357710593232848739879639392798314807395706923934933 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000) * (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 : Int) = (22800363120581482415444777550195354094461026946926999291677594955282033711121250724866839145353563518476863500326269216306839032712272232603179198988098366816979 : Int) * 4711425069249284971419914117814732743668988096080438966691808580939194038924620558065954314312214511914170309826655970662773457298825304814387200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogUp - q11EdgeS000G027082P07LogDown) / q11EdgeS000G027082P07LogDown)) + ((q11EdgeS000G027082P07LogK : Rat) * L2.hi)) = N3.frac (22800363120581482415444777550195354094461026946926999291677594955282033711121250724866839145353563518476863500326269216306839032712272232603179198988098366816979) (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544865435320 : Int) * 46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 ≤ (22800363120515271099349119930263478396616922514889591377607252621655835287267889290891991550180570218406022786818012413017560583654009431507828627625948686105901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24819883660447209260691874234126238717527945684092430947302736982814504070549356406350698863023439280481413762259220405473158569751951223299002316547683229106176 rfl
  have hInt115 : (22800363120515271099349119930263478396616922514889591377607252621655835287267889290891991550180570218406022786818012413017560583654009431507828627625948686105901 : Int) * 1099511627776 < ((544865435320 : Int)+1) * 46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21190126781440339288330724572658260732364516191693105836796956190419812715823891231012136237681780562430405669641716808030488474181889644028997683452316770893823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogK : Rat) * L2.lo))) = N3.frac (544865435320) 1099511627776 := root129_rdn_cert (544865435320 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544865435323 : Int)-1) * 46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 < (22800363120581482415444777550195354094461026946926999291677594955282033711121250724866839145353563518476863500326269216306839032712272232603179198988098366816979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5599974714199890779121267386024437772129361655708190390007240366120887096749090341801972336845088616934484299278124511033091177022491992411847349743724164808703 rfl
  have hInt119 : (22800363120581482415444777550195354094461026946926999291677594955282033711121250724866839145353563518476863500326269216306839032712272232603179198988098366816979 : Int) * 1099511627776 ≤ (544865435323 : Int) * 46010010441887548549022598806784499449892461875785536784099693173234316786373247637362835100705219842911819431900937213503647043933840867328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40410035727687657769901331420760061677763100220077346394092452807113429689624157295560862763860131225977335132622812702470555866911348874916152650256275835191296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogUp - q11EdgeS000G027082P07LogDown) / q11EdgeS000G027082P07LogDown)) + ((q11EdgeS000G027082P07LogK : Rat) * L2.hi))) = N3.frac (544865435323) 1099511627776 := root129_rup_cert (544865435323 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082P07LogPositive.lo = N3.frac (68108179415) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G027082P07LogPositive.hi = N3.frac (544865435323) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544865435320 : Int) * 137438953472 = (68108179415 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogK : Rat) * L2.lo))) = q11EdgeS000G027082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544865435323 : Int) * 1099511627776 = (544865435323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082P07LogY * q11EdgeS000G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P07LogY) * q11EdgeS000G027082P07LogP6) / ((1 : Rat) - (q11EdgeS000G027082P07LogY ^ 2))))) + ((q11EdgeS000G027082P07LogUp - q11EdgeS000G027082P07LogDown) / q11EdgeS000G027082P07LogDown)) + ((q11EdgeS000G027082P07LogK : Rat) * L2.hi))) = q11EdgeS000G027082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082P07LogValue : QI := ⟨((68108179415 : Rat) / 137438953472), ((544865435323 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P07LogValue_exact : logI q11EdgeS000G027082P07LogArgument = q11EdgeS000G027082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P07LogArgument q11EdgeS000G027082P07LogK q11EdgeS000G027082P07LogPositive q11EdgeS000G027082P07LogValue q11EdgeS000G027082P07LogK_exact q11EdgeS000G027082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07LogArgument = N3.frac (2506814023157756577988931938286081731849) (1527237284549538328814357666775375390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527237284549538328814357666775375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527237284549538328814357666775375390624 rfl
  have hInt7 : (0 : Int) * 1527237284549538328814357666775375390625 < (2506814023157756577988931938286081731849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506814023157756577988931938286081731848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P07LogPositive.lo = N3.frac (68108179415) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G027082P07LogPositive.hi = N3.frac (544865435323) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082P07LogValue.lo = N3.frac (68108179415) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G027082P07LogValue.hi = N3.frac (544865435323) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68108179415 : Int) * 137438953472 = (68108179415 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G027082P07LogPositive.lo = q11EdgeS000G027082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544865435323 : Int) * 1099511627776 = (544865435323 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082P07LogPositive.hi = q11EdgeS000G027082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P07AtanMagnitude : Rat := ((50032520221082055043 : Rat) / 1887046232812500000)
def q11EdgeS000G027082P07AtanReduced : Rat := ((1887046232812500000 : Rat) / 50032520221082055043)
def q11EdgeS000G027082P07AtanRatio : Rat := ((1887046232812500000 : Rat) / 50032520221082055043)
def q11EdgeS000G027082P07AtanDown : Rat := ((20734806741 : Rat) / 549755813888)
def q11EdgeS000G027082P07AtanUp : Rat := ((41469613483 : Rat) / 1099511627776)
def q11EdgeS000G027082P07AtanIndex : Nat := 0
theorem q11EdgeS000G027082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P07AtanArgument = q11EdgeS000G027082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P07AtanArgument = N3.frac (50032520221082055043) (1887046232812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1887046232812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887046232812499999 rfl
  have hInt5 : (0 : Int) * 1887046232812500000 ≤ (50032520221082055043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50032520221082055043 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P07AtanMagnitude = N3.frac (50032520221082055043) (1887046232812500000) := rfl
  have hInt8 : (1887046232812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1887046232812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50032520221082055043 : Int) * 1887046232812500000 = (50032520221082055043 : Int) * 1887046232812500000 := rfl
  have hBridge11 : q11EdgeS000G027082P07AtanArgument = q11EdgeS000G027082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P07AtanMagnitude = q11EdgeS000G027082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P07AtanMagnitude = N3.frac (50032520221082055043) (1887046232812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1887046232812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887046232812499999 rfl
  have hInt5 : (1 : Int) * 1887046232812500000 < (50032520221082055043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48145473988269555042 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1887046232812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1887046232812500000 * (50032520221082055043 : Int) = (1887046232812500000 : Int) * 1 * (50032520221082055043 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P07AtanMagnitude) = N3.frac (1887046232812500000) (50032520221082055043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P07AtanReduced = N3.frac (1887046232812500000) (50032520221082055043) := rfl
  have hInt14 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1887046232812500000 : Int) * 50032520221082055043 = (1887046232812500000 : Int) * 50032520221082055043 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P07AtanMagnitude) = q11EdgeS000G027082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P07AtanIndex_exact : atIdx q11EdgeS000G027082P07AtanReduced = q11EdgeS000G027082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P07AtanReduced = N3.frac (1887046232812500000) (50032520221082055043) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50032520221082055043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50032520221082055042 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1887046232812500000 : Int) * 8 < (1 : Int) * 50032520221082055043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34936150358582055042 rfl
  have hBridge13 : q11EdgeS000G027082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P07AtanIndex]
theorem q11EdgeS000G027082P07AtanRatio_exact : (q11EdgeS000G027082P07AtanReduced - (q11EdgeS000G027082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P07AtanReduced * ((q11EdgeS000G027082P07AtanIndex : Rat) / 4)) = q11EdgeS000G027082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P07AtanReduced = N3.frac (1887046232812500000) (50032520221082055043) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1887046232812500000 : Int) * 1 - (0 : Int) * 50032520221082055043) * (50032520221082055043 : Int) = (1887046232812500000 : Int) * 50032520221082055043 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P07AtanReduced - ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1887046232812500000) (50032520221082055043) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1887046232812500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50032520221082055043 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P07AtanReduced * ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P07AtanReduced * ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1887046232812500000 : Int) * 1 * (50032520221082055043 : Int) = (1887046232812500000 : Int) * 50032520221082055043 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P07AtanReduced - ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P07AtanReduced * ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1887046232812500000) (50032520221082055043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P07AtanRatio = N3.frac (1887046232812500000) (50032520221082055043) := rfl
  have hInt35 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50032520221082055043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1887046232812500000 : Int) * 50032520221082055043 = (1887046232812500000 : Int) * 50032520221082055043 := rfl
  have hBridge38 : ((q11EdgeS000G027082P07AtanReduced - ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P07AtanReduced * ((q11EdgeS000G027082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P07AtanDown_exact : rdn q11EdgeS000G027082P07AtanRatio = q11EdgeS000G027082P07AtanDown := by
  have hBridge1 : q11EdgeS000G027082P07AtanRatio = N3.frac (1887046232812500000) (50032520221082055043) := rfl
  have hInt2 : 0 < (50032520221082055043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41469613482 : Int) * 50032520221082055043 ≤ (1887046232812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29618527160541110274 rfl
  have hInt4 : (1887046232812500000 : Int) * 1099511627776 < ((41469613482 : Int)+1) * 50032520221082055043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20413993060540944768 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P07AtanRatio) = N3.frac (41469613482) 1099511627776 := root129_rdn_cert (41469613482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41469613482 : Int) * 549755813888 = (20734806741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P07AtanRatio) = q11EdgeS000G027082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P07AtanUp_exact : rup q11EdgeS000G027082P07AtanRatio = q11EdgeS000G027082P07AtanUp := by
  have hBridge1 : q11EdgeS000G027082P07AtanRatio = N3.frac (1887046232812500000) (50032520221082055043) := rfl
  have hInt2 : 0 < (50032520221082055043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41469613483 : Int)-1) * 50032520221082055043 < (1887046232812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29618527160541110273 rfl
  have hInt4 : (1887046232812500000 : Int) * 1099511627776 ≤ (41469613483 : Int) * 50032520221082055043 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20413993060540944769 rfl
  have hBridge5 : (rup q11EdgeS000G027082P07AtanRatio) = N3.frac (41469613483) 1099511627776 := root129_rup_cert (41469613483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P07AtanUp = N3.frac (41469613483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41469613483 : Int) * 1099511627776 = (41469613483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P07AtanRatio) = q11EdgeS000G027082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P07AtanH0 : Rat := ((88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383 : Rat) / (35 * 2 ^ 390))
def q11EdgeS000G027082P07AtanH1 : Rat := ((291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091 : Rat) / (105 * 2 ^ 312))
def q11EdgeS000G027082P07AtanH2 : Rat := ((193052756388183906650177247585836619018936027477014578750905886687936783 : Rat) / (35 * 2 ^ 234))
def q11EdgeS000G027082P07AtanH3 : Rat := ((91242906263876003663984147557508907655078146021 : Rat) / (7 * 2 ^ 156))
def q11EdgeS000G027082P07AtanH4 : Rat := ((301879692185904605370205 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G027082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P07AtanP1 : Rat := ((429932210586619041081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G027082P07AtanP2 : Rat := ((184841705699896941864192137378791965648561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G027082P07AtanP3 : Rat := ((79469403140157953137363601484784433081416673804755946067534441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G027082P07AtanP4 : Rat := ((34166456166047313606782035472228624063727452445944695591806396369614616645361370721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G027082P07AtanP5 : Rat := ((14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G027082P07AtanP6 : Rat := ((6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G027082P07AtanH6_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 6 0 = q11EdgeS000G027082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P07AtanH5_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 5 1 = q11EdgeS000G027082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-429932210586619041081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH6)) = q11EdgeS000G027082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P07AtanDown ^ 2) 5 0 q11EdgeS000G027082P07AtanH6 q11EdgeS000G027082P07AtanH5 q11EdgeS000G027082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a0a77611ff27a40 : q11EdgeS000G027082P07AtanH4 = N3.frac (301879692185904605370205) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanH4_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 4 2 = q11EdgeS000G027082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH4 = N3.frac (301879692185904605370205) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a0a77611ff27a40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-429932210586619041081 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-39084746416965367371 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH5) = N3.frac (-39084746416965367371) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-39084746416965367371 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301879692185904605370205 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH5)) = N3.frac (301879692185904605370205) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301879692185904605370205 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301879692185904605370205 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH5)) = q11EdgeS000G027082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P07AtanDown ^ 2) 4 1 q11EdgeS000G027082P07AtanH5 q11EdgeS000G027082P07AtanH4 q11EdgeS000G027082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f42ed32caef35629 : q11EdgeS000G027082P07AtanH3 = N3.frac (91242906263876003663984147557508907655078146021) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanH3_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 3 3 = q11EdgeS000G027082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH3 = N3.frac (91242906263876003663984147557508907655078146021) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f42ed32caef35629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P07AtanH4 = N3.frac (301879692185904605370205) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a0a77611ff27a40
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-429932210586619041081 : Int) * (301879692185904605370205 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-14420867043632674820879212465540153345376845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH4) = N3.frac (-14420867043632674820879212465540153345376845) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-14420867043632674820879212465540153345376845 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91242906263876003663984147557508907655078146021 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH4)) = N3.frac (91242906263876003663984147557508907655078146021) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91242906263876003663984147557508907655078146021 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91242906263876003663984147557508907655078146021 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH4)) = q11EdgeS000G027082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P07AtanDown ^ 2) 3 2 q11EdgeS000G027082P07AtanH4 q11EdgeS000G027082P07AtanH3 q11EdgeS000G027082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dd4827958635ae8c : q11EdgeS000G027082P07AtanH2 = N3.frac (193052756388183906650177247585836619018936027477014578750905886687936783) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanH2_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 2 4 = q11EdgeS000G027082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH2 = N3.frac (193052756388183906650177247585836619018936027477014578750905886687936783) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dd4827958635ae8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P07AtanH3 = N3.frac (91242906263876003663984147557508907655078146021) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f42ed32caef35629
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-429932210586619041081 : Int) * (91242906263876003663984147557508907655078146021 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-39228264390375879599183311584018729939004748751248958728958315688701 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH3) = N3.frac (-39228264390375879599183311584018729939004748751248958728958315688701) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-39228264390375879599183311584018729939004748751248958728958315688701 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193052756388183906650177247585836619018936027477014578750905886687936783 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH3)) = N3.frac (193052756388183906650177247585836619018936027477014578750905886687936783) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193052756388183906650177247585836619018936027477014578750905886687936783 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193052756388183906650177247585836619018936027477014578750905886687936783 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH3)) = q11EdgeS000G027082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P07AtanDown ^ 2) 2 3 q11EdgeS000G027082P07AtanH3 q11EdgeS000G027082P07AtanH2 q11EdgeS000G027082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_948ec7f2d7dd9f3d : q11EdgeS000G027082P07AtanH1 = N3.frac (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanH1_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 1 5 = q11EdgeS000G027082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH1 = N3.frac (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_948ec7f2d7dd9f3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P07AtanH2 = N3.frac (193052756388183906650177247585836619018936027477014578750905886687936783) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dd4827958635ae8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-429932210586619041081 : Int) * (193052756388183906650177247585836619018936027477014578750905886687936783 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-82999598313811947703024741264499298211226597827836981464045767321267811464435948733807982423 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH2) = N3.frac (-82999598313811947703024741264499298211226597827836981464045767321267811464435948733807982423) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-82999598313811947703024741264499298211226597827836981464045767321267811464435948733807982423 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH2)) = N3.frac (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH2)) = q11EdgeS000G027082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P07AtanDown ^ 2) 1 4 q11EdgeS000G027082P07AtanH2 q11EdgeS000G027082P07AtanH1 q11EdgeS000G027082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_07f6ced2c4210f35 : q11EdgeS000G027082P07AtanH0 = N3.frac (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanH0_exact : hsum (-q11EdgeS000G027082P07AtanDown ^ 2) 0 6 = q11EdgeS000G027082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge8 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (-429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P07AtanH0 = N3.frac (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07f6ced2c4210f35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P07AtanH1 = N3.frac (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_948ec7f2d7dd9f3d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-429932210586619041081 : Int) * (291780478772370489484335299666574955273704829122465109946804957517480299699678642352250423876091 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-41815275414875772048795029461742067104186683787521658707127427778773459326662136900478866890339222555892763194231457 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH1) = N3.frac (-41815275414875772048795029461742067104186683787521658707127427778773459326662136900478866890339222555892763194231457) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-41815275414875772048795029461742067104186683787521658707127427778773459326662136900478866890339222555892763194231457 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH1)) = N3.frac (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P07AtanDown ^ 2)) * q11EdgeS000G027082P07AtanH1)) = q11EdgeS000G027082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P07AtanDown ^ 2) 0 5 q11EdgeS000G027082P07AtanH1 q11EdgeS000G027082P07AtanH0 q11EdgeS000G027082P07AtanH1_exact hBridge33
theorem q11EdgeS000G027082P07AtanP0_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3963ab2f2371832d : q11EdgeS000G027082P07AtanP1 = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanP1_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP1 = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3963ab2f2371832d
  have hBridge2 : q11EdgeS000G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge10 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (429932210586619041081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07AtanP0 * (q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429932210586619041081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (429932210586619041081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P07AtanP0 * (q11EdgeS000G027082P07AtanDown ^ 2)) = q11EdgeS000G027082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07AtanDown ^ 2) 0 q11EdgeS000G027082P07AtanP0 q11EdgeS000G027082P07AtanP1 q11EdgeS000G027082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ed2acd6550e01d3 : q11EdgeS000G027082P07AtanP2 = N3.frac (184841705699896941864192137378791965648561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanP2_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP2 = N3.frac (184841705699896941864192137378791965648561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ed2acd6550e01d3
  have hBridge2 : q11EdgeS000G027082P07AtanP1 = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3963ab2f2371832d
  have hBridge3 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge10 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429932210586619041081 : Int) * (429932210586619041081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (184841705699896941864192137378791965648561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07AtanP1 * (q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (184841705699896941864192137378791965648561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184841705699896941864192137378791965648561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (184841705699896941864192137378791965648561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P07AtanP1 * (q11EdgeS000G027082P07AtanDown ^ 2)) = q11EdgeS000G027082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07AtanDown ^ 2) 1 q11EdgeS000G027082P07AtanP1 q11EdgeS000G027082P07AtanP2 q11EdgeS000G027082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_01994bdb5274fcf9 : q11EdgeS000G027082P07AtanP3 = N3.frac (79469403140157953137363601484784433081416673804755946067534441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanP3_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP3 = N3.frac (79469403140157953137363601484784433081416673804755946067534441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_01994bdb5274fcf9
  have hBridge2 : q11EdgeS000G027082P07AtanP2 = N3.frac (184841705699896941864192137378791965648561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ed2acd6550e01d3
  have hBridge3 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge10 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184841705699896941864192137378791965648561 : Int) * (429932210586619041081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (79469403140157953137363601484784433081416673804755946067534441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07AtanP2 * (q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (79469403140157953137363601484784433081416673804755946067534441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79469403140157953137363601484784433081416673804755946067534441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (79469403140157953137363601484784433081416673804755946067534441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P07AtanP2 * (q11EdgeS000G027082P07AtanDown ^ 2)) = q11EdgeS000G027082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07AtanDown ^ 2) 2 q11EdgeS000G027082P07AtanP2 q11EdgeS000G027082P07AtanP3 q11EdgeS000G027082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe805e1cacbe8922 : q11EdgeS000G027082P07AtanP4 = N3.frac (34166456166047313606782035472228624063727452445944695591806396369614616645361370721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanP4_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP4 = N3.frac (34166456166047313606782035472228624063727452445944695591806396369614616645361370721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe805e1cacbe8922
  have hBridge2 : q11EdgeS000G027082P07AtanP3 = N3.frac (79469403140157953137363601484784433081416673804755946067534441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_01994bdb5274fcf9
  have hBridge3 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge10 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79469403140157953137363601484784433081416673804755946067534441 : Int) * (429932210586619041081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (34166456166047313606782035472228624063727452445944695591806396369614616645361370721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07AtanP3 * (q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (34166456166047313606782035472228624063727452445944695591806396369614616645361370721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34166456166047313606782035472228624063727452445944695591806396369614616645361370721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (34166456166047313606782035472228624063727452445944695591806396369614616645361370721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P07AtanP3 * (q11EdgeS000G027082P07AtanDown ^ 2)) = q11EdgeS000G027082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07AtanDown ^ 2) 3 q11EdgeS000G027082P07AtanP3 q11EdgeS000G027082P07AtanP4 q11EdgeS000G027082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55a45c62cc756d20 : q11EdgeS000G027082P07AtanP5 = N3.frac (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanP5_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP5 = N3.frac (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_55a45c62cc756d20
  have hBridge2 : q11EdgeS000G027082P07AtanP4 = N3.frac (34166456166047313606782035472228624063727452445944695591806396369614616645361370721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe805e1cacbe8922
  have hBridge3 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge10 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34166456166047313606782035472228624063727452445944695591806396369614616645361370721 : Int) * (429932210586619041081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07AtanP4 * (q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P07AtanP4 * (q11EdgeS000G027082P07AtanDown ^ 2)) = q11EdgeS000G027082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07AtanDown ^ 2) 4 q11EdgeS000G027082P07AtanP4 q11EdgeS000G027082P07AtanP5 q11EdgeS000G027082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15d85ab31d0cbe4c : q11EdgeS000G027082P07AtanP6 = N3.frac (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanP6_exact : (q11EdgeS000G027082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P07AtanP6 = N3.frac (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15d85ab31d0cbe4c
  have hBridge2 : q11EdgeS000G027082P07AtanP5 = N3.frac (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_55a45c62cc756d20
  have hBridge3 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20734806741 : Int) * (20734806741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (429932210586619041081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P07AtanDown ^ 2) = (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanDown) := pow_two q11EdgeS000G027082P07AtanDown
  have hBridge10 : (q11EdgeS000G027082P07AtanDown ^ 2) = N3.frac (429932210586619041081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14689260027379542256789566316960207115873606922018748101937687198548305021588526424732131749072769589401 : Int) * (429932210586619041081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P07AtanP5 * (q11EdgeS000G027082P07AtanDown ^ 2)) = N3.frac (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P07AtanP5 * (q11EdgeS000G027082P07AtanDown ^ 2)) = q11EdgeS000G027082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P07AtanDown ^ 2) 5 q11EdgeS000G027082P07AtanP5 q11EdgeS000G027082P07AtanP6 q11EdgeS000G027082P07AtanP5_exact hBridge19
def q11EdgeS000G027082P07AtanSeries : QI := ⟨((7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Rat) / (455 * 2 ^ 507)), ((7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G027082P07AtanShifted : QI := ⟨((7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Rat) / (455 * 2 ^ 507)), ((7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G027082P07AtanPositive : QI := ⟨((5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS000G027082P07AtanValue : QI := ⟨((842829429901 : Rat) / 549755813888), ((421414714951 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_027fe523cf099e0c : q11EdgeS000G027082P07AtanSeries.lo = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a295edb411e3fe1e : q11EdgeS000G027082P07AtanSeries.hi = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanSeries_exact : atser q11EdgeS000G027082P07AtanRatio = q11EdgeS000G027082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P07AtanRatio q11EdgeS000G027082P07AtanDown q11EdgeS000G027082P07AtanUp q11EdgeS000G027082P07AtanH0 q11EdgeS000G027082P07AtanP6 q11EdgeS000G027082P07AtanSeries
    q11EdgeS000G027082P07AtanDown_exact q11EdgeS000G027082P07AtanUp_exact q11EdgeS000G027082P07AtanH0_exact q11EdgeS000G027082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07AtanDown = N3.frac (20734806741) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082P07AtanUp = N3.frac (41469613483) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P07AtanH0 = N3.frac (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07f6ced2c4210f35
  have hBridge7 : q11EdgeS000G027082P07AtanP6 = N3.frac (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15d85ab31d0cbe4c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20734806741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20734806741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (20734806741 : Int) * (88218678604508757663456254794859952856274429282055078877497049797731643308827089632667477544051871812850953935093036383 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (1829197251810880661393768161279075722635221240423483439842412541353618764188875482918844827191872876118769850081647567256386657803 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanH0) = N3.frac (1829197251810880661393768161279075722635221240423483439842412541353618764188875482918844827191872876118769850081647567256386657803) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20734806741 : Int) * (6315386035452946742700776635506876381846319509803745979090737095823356472112988823450642435518213729321987913633272721182481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) = N3.frac (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) / (13 : Rat)) = N3.frac (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((1829197251810880661393768161279075722635221240423483439842412541353618764188875482918844827191872876118769850081647567256386657803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanH0) - ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) / (13 : Rat))) = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((1829197251810880661393768161279075722635221240423483439842412541353618764188875482918844827191872876118769850081647567256386657803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (130948308939927025108866055927843280354160755797918527714302260585136894723214379170142039652763715863024304351123709021065920529904421 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (7186932307367462439894852141240779767725471245356263654918281195934004296849798603757555351408848652538360002923763353886866034938884264658562328390401551 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanH0) + ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) / (13 : Rat))) = N3.frac (7186932307367462439894852141240779767725471245356263654918281195934004296849798603757555351408848652538360002923763353886866034938884264658562328390401551) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41469613483 : Int) * 549755813888 - (20734806741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G027082P07AtanUp - q11EdgeS000G027082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((7186932307367462439894852141240779767725471245356263654918281195934004296849798603757555351408848652538360002923763353886866034938884264658562328390401551 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanH0) + ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P07AtanUp - q11EdgeS000G027082P07AtanDown)) = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P07AtanSeries.lo = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_027fe523cf099e0c
  have hBridge52 : q11EdgeS000G027082P07AtanSeries.hi = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a295edb411e3fe1e
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanH0) - ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) / (13 : Rat))) = q11EdgeS000G027082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanH0) + ((q11EdgeS000G027082P07AtanDown * q11EdgeS000G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P07AtanUp - q11EdgeS000G027082P07AtanDown)) = q11EdgeS000G027082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff488e482ae13ce8 : q11EdgeS000G027082P07AtanShifted.lo = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6834216daa807eed : q11EdgeS000G027082P07AtanShifted.hi = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanShifted_exact : atanS q11EdgeS000G027082P07AtanReduced = q11EdgeS000G027082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P07AtanReduced q11EdgeS000G027082P07AtanRatio q11EdgeS000G027082P07AtanIndex q11EdgeS000G027082P07AtanSeries q11EdgeS000G027082P07AtanShifted
    q11EdgeS000G027082P07AtanIndex_exact q11EdgeS000G027082P07AtanRatio_exact q11EdgeS000G027082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07AtanSeries.lo = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_027fe523cf099e0c
  have hBridge5 : q11EdgeS000G027082P07AtanSeries.hi = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a295edb411e3fe1e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P07AtanSeries.lo) = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P07AtanSeries.hi) = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P07AtanShifted.lo = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff488e482ae13ce8
  have hBridge17 : q11EdgeS000G027082P07AtanShifted.hi = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6834216daa807eed
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P07AtanSeries.lo) = q11EdgeS000G027082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P07AtanSeries.hi) = q11EdgeS000G027082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a318ee4c916f18f7 : q11EdgeS000G027082P07AtanPositive.lo = N3.frac (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e93df2ad0956a0b : q11EdgeS000G027082P07AtanPositive.hi = N3.frac (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P07AtanPositive_exact : atanP q11EdgeS000G027082P07AtanMagnitude = q11EdgeS000G027082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P07AtanMagnitude q11EdgeS000G027082P07AtanReduced q11EdgeS000G027082P07AtanShifted q11EdgeS000G027082P07AtanPositive
    q11EdgeS000G027082P07AtanReduced_exact q11EdgeS000G027082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07AtanMagnitude = N3.frac (50032520221082055043) (1887046232812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1887046232812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887046232812499999 rfl
  have hInt7 : (1 : Int) * 1887046232812500000 < (50032520221082055043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48145473988269555042 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P07AtanShifted.lo = N3.frac (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff488e482ae13ce8
  have hBridge24 : q11EdgeS000G027082P07AtanShifted.hi = N3.frac (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6834216daa807eed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (7186932307540850573487842432412487133393914930551040529297256034024936476614147253801866063952151786924821043802391436609063302201753994753054048338443791 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P07AtanShifted.hi) = N3.frac (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (7186932307367462430728470515445888010104847330407234030127028290079707356848640362797972720783842110628417227230303243475164730360224633183947891297092081 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P07AtanShifted.lo) = N3.frac (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P07AtanPositive.lo = N3.frac (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a318ee4c916f18f7
  have hBridge46 : q11EdgeS000G027082P07AtanPositive.hi = N3.frac (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e93df2ad0956a0b
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P07AtanShifted.hi) = q11EdgeS000G027082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P07AtanShifted.lo) = q11EdgeS000G027082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P07AtanValue_exact : atanI q11EdgeS000G027082P07AtanArgument = q11EdgeS000G027082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P07AtanArgument q11EdgeS000G027082P07AtanMagnitude q11EdgeS000G027082P07AtanPositive q11EdgeS000G027082P07AtanValue
    q11EdgeS000G027082P07AtanMagnitude_exact q11EdgeS000G027082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07AtanArgument = N3.frac (50032520221082055043) (1887046232812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1887046232812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887046232812499999 rfl
  have hInt7 : (0 : Int) * 1887046232812500000 ≤ (50032520221082055043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50032520221082055043 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P07AtanPositive.lo = N3.frac (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a318ee4c916f18f7
  have hBridge10 : q11EdgeS000G027082P07AtanPositive.hi = N3.frac (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e93df2ad0956a0b
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1685658859802 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 585074846910836154876843194374899770687019808297653793725038040531003878887000973589693779311649356382135007739242625618874519094857882810930607290710159012133972475904 rfl
  have hInt13 : (5574669715415664030053900409054780015784307233966155578477634667054086019760982925186278771434088963787462071494057242773190147490546378056794075502939165133593915160429 : Int) * 1099511627776 < ((1685658859802 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3051137864497231596236441258888180342248947308278504602795707986040629122490262020726438769536706091624831401630971808729743282976377111913836189714089840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P07AtanPositive.lo) = N3.frac (1685658859802) 1099511627776 := root129_rdn_cert (1685658859802 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1685658859804 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 585075059134082534167267077178261742443910613888505527923848755860771545484009053448605396887746149299203246534331627388318812361463271657186890367325729395861018902527 rfl
  have hInt17 : (5574669715418971146442461338581794855640205298386092776588133360668148702608254679210660170678041732240648336818790814468446128444897323610516270597000321148172338989203 : Int) * 1099511627776 ≤ (1685658859804 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3051137652273985216946017376084818370492056502687652868596897270710861455893253940867527151960609298707763162835882806960298989709771723067579906637474270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS000G027082P07AtanPositive.hi) = N3.frac (1685658859804) 1099511627776 := root129_rup_cert (1685658859804 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P07AtanValue.lo = N3.frac (842829429901) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G027082P07AtanValue.hi = N3.frac (421414714951) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685658859802 : Int) * 549755813888 = (842829429901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P07AtanPositive.lo) = q11EdgeS000G027082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685658859804 : Int) * 274877906944 = (421414714951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P07AtanPositive.hi) = q11EdgeS000G027082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P07 : EV := ⟨⟨((-977483113953 : Rat) / 1099511627776), ((-488741556975 : Rat) / 549755813888)⟩, ⟨((68108179415 : Rat) / 274877906944), ((544865435323 : Rat) / 2199023255552)⟩, ⟨((842829429901 : Rat) / 549755813888), ((421414714951 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G027082P07AtU_exact : edge q11EdgeS000G027082P07U q11EdgeS000G027082Y = q11EdgeS000G027082P07 := by
  refine q11Edge082_exact q11EdgeS000G027082P07U q11EdgeS000G027082Y q11EdgeS000G027082P07LogArgument q11EdgeS000G027082P07AtanArgument q11EdgeS000G027082P07LogValue q11EdgeS000G027082P07AtanValue q11EdgeS000G027082P07
    q11EdgeS000G027082P07LogArgument_exact q11EdgeS000G027082P07AtanArgument_exact q11EdgeS000G027082P07LogValue_exact q11EdgeS000G027082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P07U = N3.frac (50032520221082055043) (39079883374308300625) := rfl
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
  have hInt17 : 0 < (39079883374308300625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39079883374308300624 rfl
  have hInt18 : (0 : Int) * 39079883374308300625 ≤ (50032520221082055043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50032520221082055043 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P07LogValue.lo = N3.frac (68108179415) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G027082P07LogValue.hi = N3.frac (544865435323) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (68108179415 : Int) * (274877906944 : Int) = (68108179415 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) = N3.frac (68108179415) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544865435323 : Int) * (2199023255552 : Int) = (544865435323 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) = N3.frac (544865435323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P07AtanValue.lo = N3.frac (842829429901) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G027082P07AtanValue.hi = N3.frac (421414714951) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((68108179415 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-206769727529 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) - (1 : Rat)) = N3.frac (-206769727529) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10742196545545489779565527040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50032520221082055043 : Int) * (-206769727529 : Int) * (10742196545545489779565527040000 : Int) = (-10345210573702319362792490378747 : Int) * 39079883374308300625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10345210573702319362792490378747) (10742196545545489779565527040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (842829429901 : Int) * (1074219654554548977956552704 : Int) = (79522905029909454741328125 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.lo) = N3.frac (79522905029909454741328125) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10742196545545489779565527040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10742196545545489779565527040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10345210573702319362792490378747 : Int) * 1074219654554548977956552704 + (79522905029909454741328125 : Int) * 10742196545545489779565527040000) * (10742196545545489779565527040000 : Int) = (-9549981523403224815379209128747 : Int) * 10742196545545489779565527040000 * 1074219654554548977956552704 := rfl
  have hBridge57 : ((q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.lo)) = N3.frac (-9549981523403224815379209128747) (10742196545545489779565527040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544865435323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654157820229 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654157820229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39079883374308300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85937572364363918236524216320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50032520221082055043 : Int) * (-1654157820229 : Int) * (85937572364363918236524216320000 : Int) = (-82761684589468457341676676864847 : Int) * 39079883374308300625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82761684589468457341676676864847) (85937572364363918236524216320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (421414714951 : Int) * (537109827277274488978276352 : Int) = (39761452515001903526484375 : Int) * 62527813398893281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.hi) = N3.frac (39761452515001903526484375) (537109827277274488978276352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85937572364363918236524216320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85937572364363918236524216320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82761684589468457341676676864847 : Int) * 537109827277274488978276352 + (39761452515001903526484375 : Int) * 85937572364363918236524216320000) * (85937572364363918236524216320000 : Int) = (-76399852187068152777439176864847 : Int) * 85937572364363918236524216320000 * 537109827277274488978276352 := rfl
  have hBridge77 : ((q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.hi)) = N3.frac (-76399852187068152777439176864847) (85937572364363918236524216320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10742196545545489779565527040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-977483113953 : Int) * 10742196545545489779565527040000 ≤ (-9549981523403224815379209128747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7160984778975610614690063843328 rfl
  have hInt80 : (-9549981523403224815379209128747 : Int) * 1099511627776 < ((-977483113953 : Int)+1) * 10742196545545489779565527040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3581211766569879164875463196671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.lo))) = N3.frac (-977483113953) 1099511627776 := root129_rdn_cert (-977483113953 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85937572364363918236524216320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-977483113950 : Int)-1) * 85937572364363918236524216320000 < (-76399852187068152777439176864847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58746063853642707792048557129727 rfl
  have hInt84 : (-76399852187068152777439176864847 : Int) * 1099511627776 ≤ (-977483113950 : Int) * 85937572364363918236524216320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27191508510721210444475659190272 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.hi))) = N3.frac (-977483113950) 1099511627776 := root129_rup_cert (-977483113950 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P07.g.lo = N3.frac (-977483113953) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-977483113953 : Int) * 1099511627776 = (-977483113953 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.lo))) = q11EdgeS000G027082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P07.g.hi = N3.frac (-488741556975) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-977483113950 : Int) * 549755813888 = (-488741556975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P07AtanValue.hi))) = q11EdgeS000G027082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P07.l.lo = N3.frac (68108179415) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (68108179415 : Int) * 274877906944 = (68108179415 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.lo) = q11EdgeS000G027082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P07.l.hi = N3.frac (544865435323) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544865435323 : Int) * 2199023255552 = (544865435323 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P07LogValue.hi) = q11EdgeS000G027082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P07.a.lo = N3.frac (842829429901) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842829429901 : Int) * 549755813888 = (842829429901 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G027082P07AtanValue.lo = q11EdgeS000G027082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P07.a.hi = N3.frac (421414714951) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421414714951 : Int) * 274877906944 = (421414714951 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G027082P07AtanValue.hi = q11EdgeS000G027082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P07_exact : edge (q11EdgeS000G027082X - pinnedEdge 7) q11EdgeS000G027082Y = q11EdgeS000G027082P07 := by
  rw [q11EdgeS000G027082P07U_exact]
  exact q11EdgeS000G027082P07AtU_exact

end Li2Lean.P0.Q11Data
end
