/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082P00U : Rat := ((17235724644535715271 : Rat) / 8038669054133645000)
def q11EdgeS002G010082P00LogArgument : Rat := ((298692479116513790489370667899582603441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082P00AtanArgument : Rat := ((1915080516059523919 : Rat) / 141520626000000000)
theorem q11EdgeS002G010082P00U_exact : q11EdgeS002G010082X - pinnedEdge 0 = q11EdgeS002G010082P00U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (8 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (17235724644535715271 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 0) = N3.frac (17235724644535715271) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P00U = N3.frac (17235724644535715271) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17235724644535715271 : Int) * 8038669054133645000 = (17235724644535715271 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 0) = q11EdgeS002G010082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P00LogArgument_exact : q11EdgeS002G010082P00U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P00LogArgument := by
  have hBridge1 : q11EdgeS002G010082P00U = N3.frac (17235724644535715271) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17235724644535715271 : Int) * (17235724644535715271 : Int) * (64620200161885910767461520986025000000 : Int) = (297070204022255808533370667899582603441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082P00U * q11EdgeS002G010082P00U) = N3.frac (297070204022255808533370667899582603441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00U ^ 2) = (q11EdgeS002G010082P00U * q11EdgeS002G010082P00U) := pow_two q11EdgeS002G010082P00U
  have hBridge8 : (q11EdgeS002G010082P00U ^ 2) = N3.frac (297070204022255808533370667899582603441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((297070204022255808533370667899582603441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (298692479116513790489370667899582603441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P00U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (298692479116513790489370667899582603441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P00LogArgument = N3.frac (298692479116513790489370667899582603441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298692479116513790489370667899582603441 : Int) * 64620200161885910767461520986025000000 = (298692479116513790489370667899582603441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P00U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P00AtanArgument_exact : q11EdgeS002G010082P00U / q11EdgeS002G010082Y = q11EdgeS002G010082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P00U = N3.frac (17235724644535715271) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141520626000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17235724644535715271 : Int) * 1607733810826729 * (141520626000000000 : Int) = (1915080516059523919 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P00U / q11EdgeS002G010082Y) = N3.frac (1915080516059523919) (141520626000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P00AtanArgument = N3.frac (1915080516059523919) (141520626000000000) := rfl
  have hInt10 : (141520626000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141520626000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1915080516059523919 : Int) * 141520626000000000 = (1915080516059523919 : Int) * 141520626000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P00U / q11EdgeS002G010082Y) = q11EdgeS002G010082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P00LogK : Int := 2
def q11EdgeS002G010082P00LogDown : Rat := ((1270561887363 : Rat) / 1099511627776)
def q11EdgeS002G010082P00LogUp : Rat := ((317640471841 : Rat) / 274877906944)
def q11EdgeS002G010082P00LogY : Rat := ((171050259587 : Rat) / 2370073515139)
theorem q11EdgeS002G010082P00LogK_exact : logRed q11EdgeS002G010082P00LogArgument = q11EdgeS002G010082P00LogK := by
  have hBridge1 : q11EdgeS002G010082P00LogArgument = N3.frac (298692479116513790489370667899582603441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9767417355495525975190131883862793839 : Int) * 298692479116513790489370667899582603441 + (45147710733947642921065994650422233179 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P00LogArgument.num = (298692479116513790489370667899582603441 : Int) ∧ q11EdgeS002G010082P00LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-9767417355495525975190131883862793839) (45147710733947642921065994650422233179) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 298692479116513790489370667899582603441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (298692479116513790489370667899582603441 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 298692479116513790489370667899582603441 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298692479116513790489370667899582603441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (298692479116513790489370667899582603441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P00LogArgument / pow2z (2 : Int)) = N3.frac (298692479116513790489370667899582603441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (258480800647543643069846083944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258480800647543643069846083944099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (298692479116513790489370667899582603441 : Int) * 3 ≤ (4 : Int) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137845765240633200811272332077652189677 rfl
  have hBridge42 : (q11EdgeS002G010082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (258480800647543643069846083944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258480800647543643069846083944099999999 rfl
  have hInt45 : (2 : Int) * 258480800647543643069846083944100000000 ≤ (298692479116513790489370667899582603441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379115836054454085328419835810547810323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 298692479116513790489370667899582603441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G010082P00LogDown_exact : rdn (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK) = q11EdgeS002G010082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogArgument = N3.frac (298692479116513790489370667899582603441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298692479116513790489370667899582603441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (298692479116513790489370667899582603441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK) = N3.frac (298692479116513790489370667899582603441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (258480800647543643069846083944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270561887363 : Int) * 258480800647543643069846083944100000000 ≤ (298692479116513790489370667899582603441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4560454583315038168152231977508777216 rfl
  have hInt18 : (298692479116513790489370667899582603441 : Int) * 1099511627776 < ((1270561887363 : Int)+1) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253920346064228604901693851966591222783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK)) = N3.frac (1270561887363) 1099511627776 := root129_rdn_cert (1270561887363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P00LogDown = N3.frac (1270561887363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270561887363 : Int) * 1099511627776 = (1270561887363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK)) = q11EdgeS002G010082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P00LogUp_exact : rup (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK) = q11EdgeS002G010082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogArgument = N3.frac (298692479116513790489370667899582603441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298692479116513790489370667899582603441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (298692479116513790489370667899582603441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK) = N3.frac (298692479116513790489370667899582603441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (258480800647543643069846083944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270561887364 : Int)-1) * 258480800647543643069846083944100000000 < (298692479116513790489370667899582603441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4560454583315038168152231977508777215 rfl
  have hInt18 : (298692479116513790489370667899582603441 : Int) * 1099511627776 ≤ (1270561887364 : Int) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253920346064228604901693851966591222784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK)) = N3.frac (1270561887364) 1099511627776 := root129_rup_cert (1270561887364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P00LogUp = N3.frac (317640471841) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270561887364 : Int) * 274877906944 = (317640471841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P00LogArgument / pow2z q11EdgeS002G010082P00LogK)) = q11EdgeS002G010082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P00LogY_exact : logCoordinate q11EdgeS002G010082P00LogDown = q11EdgeS002G010082P00LogY := by
  have hBridge1 : q11EdgeS002G010082P00LogDown = N3.frac (1270561887363) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1270561887363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (171050259587 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P00LogDown - (1 : Rat)) = N3.frac (171050259587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1270561887363 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2370073515139 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P00LogDown + (1 : Rat)) = N3.frac (2370073515139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171050259587 : Int) * 1099511627776 * (2370073515139 : Int) = (171050259587 : Int) * 1099511627776 * (2370073515139 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P00LogDown - (1 : Rat)) / (q11EdgeS002G010082P00LogDown + (1 : Rat))) = N3.frac (171050259587) (2370073515139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P00LogDown = ((q11EdgeS002G010082P00LogDown - (1 : Rat)) / (q11EdgeS002G010082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P00LogDown = N3.frac (171050259587) (2370073515139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt23 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171050259587 : Int) * 2370073515139 = (171050259587 : Int) * 2370073515139 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P00LogDown = q11EdgeS002G010082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P00LogH0 : Rat := ((19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188 : Rat) / 19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465)
def q11EdgeS002G010082P00LogH1 : Rat := ((1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467 : Rat) / 3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665)
def q11EdgeS002G010082P00LogH2 : Rat := ((123288753278698494774527803474653972488225187614795208585947254592586823524448 : Rat) / 614149555925778863721172231263430575439209265048370104217908238007849909752865)
def q11EdgeS002G010082P00LogH3 : Rat := ((3136503475303740035228119889123044666568101812290975 : Rat) / 21866561876901248950978087273125154124136424583641413)
def q11EdgeS002G010082P00LogH4 : Rat := ((62053056860539713052777652 : Rat) / 556107598249170230556742779)
def q11EdgeS002G010082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P00LogP1 : Rat := ((29258191304780085410569 : Rat) / 5617248467163335662189321)
def q11EdgeS002G010082P00LogP2 : Rat := ((856041758427108996768382904231734605296903761 : Rat) / 31553480341848844085105465040584637985766846441041)
def q11EdgeS002G010082P00LogP3 : Rat := ((25046233532940694853695684828138979901579555255307174676544165250009 : Rat) / 177243739083918863988794294736920800992556786449746061823350140839206323161)
def q11EdgeS002G010082P00LogP4 : Rat := ((732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121 : Rat) / 995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681)
def q11EdgeS002G010082P00LogP5 : Rat := ((21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849 : Rat) / 5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601)
def q11EdgeS002G010082P00LogP6 : Rat := ((627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081 : Rat) / 31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921)
theorem q11EdgeS002G010082P00LogH6_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 6 0 = q11EdgeS002G010082P00LogH6 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P00LogH5_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 5 1 = q11EdgeS002G010082P00LogH5 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29258191304780085410569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5617248467163335662189321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH6)) = q11EdgeS002G010082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 5 0 q11EdgeS002G010082P00LogH6 q11EdgeS002G010082P00LogH5 q11EdgeS002G010082P00LogH6_exact hBridge32
theorem q11EdgeS002G010082P00LogH4_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 4 2 = q11EdgeS002G010082P00LogH4 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH4 = N3.frac (62053056860539713052777652) (556107598249170230556742779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61789733138796692284082531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29258191304780085410569 : Int) * (1 : Int) * (61789733138796692284082531 : Int) = (29258191304780085410569 : Int) * 5617248467163335662189321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH5) = N3.frac (29258191304780085410569) (61789733138796692284082531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61789733138796692284082531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556107598249170230556742779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61789733138796692284082531 + (29258191304780085410569 : Int) * 9) * (556107598249170230556742779 : Int) = (62053056860539713052777652 : Int) * 9 * 61789733138796692284082531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH5)) = N3.frac (62053056860539713052777652) (556107598249170230556742779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556107598249170230556742779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556107598249170230556742779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62053056860539713052777652 : Int) * 556107598249170230556742779 = (62053056860539713052777652 : Int) * 556107598249170230556742779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH5)) = q11EdgeS002G010082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 4 1 q11EdgeS002G010082P00LogH5 q11EdgeS002G010082P00LogH4 q11EdgeS002G010082P00LogH5_exact hBridge32
theorem q11EdgeS002G010082P00LogH3_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 3 3 = q11EdgeS002G010082P00LogH3 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH3 = N3.frac (3136503475303740035228119889123044666568101812290975) (21866561876901248950978087273125154124136424583641413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P00LogH4 = N3.frac (62053056860539713052777652) (556107598249170230556742779) := rfl
  have hInt19 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556107598249170230556742779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3123794553843035564425441039017879160590917797663059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29258191304780085410569 : Int) * (62053056860539713052777652 : Int) * (3123794553843035564425441039017879160590917797663059 : Int) = (1815560208672067257525550015023643711026287803988 : Int) * 5617248467163335662189321 * 556107598249170230556742779 := rfl
  have hBridge23 : ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH4) = N3.frac (1815560208672067257525550015023643711026287803988) (3123794553843035564425441039017879160590917797663059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3123794553843035564425441039017879160590917797663059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21866561876901248950978087273125154124136424583641413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3123794553843035564425441039017879160590917797663059 + (1815560208672067257525550015023643711026287803988 : Int) * 7) * (21866561876901248950978087273125154124136424583641413 : Int) = (3136503475303740035228119889123044666568101812290975 : Int) * 7 * 3123794553843035564425441039017879160590917797663059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH4)) = N3.frac (3136503475303740035228119889123044666568101812290975) (21866561876901248950978087273125154124136424583641413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21866561876901248950978087273125154124136424583641413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21866561876901248950978087273125154124136424583641413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3136503475303740035228119889123044666568101812290975 : Int) * 21866561876901248950978087273125154124136424583641413 = (3136503475303740035228119889123044666568101812290975 : Int) * 21866561876901248950978087273125154124136424583641413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH4)) = q11EdgeS002G010082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 3 2 q11EdgeS002G010082P00LogH4 q11EdgeS002G010082P00LogH3 q11EdgeS002G010082P00LogH4_exact hBridge32
theorem q11EdgeS002G010082P00LogH2_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 2 4 = q11EdgeS002G010082P00LogH2 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH2 = N3.frac (123288753278698494774527803474653972488225187614795208585947254592586823524448) (614149555925778863721172231263430575439209265048370104217908238007849909752865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P00LogH3 = N3.frac (3136503475303740035228119889123044666568101812290975) (21866561876901248950978087273125154124136424583641413) := rfl
  have hInt19 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21866561876901248950978087273125154124136424583641413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122829911185155772744234446252686115087841853009674020843581647601569981950573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29258191304780085410569 : Int) * (3136503475303740035228119889123044666568101812290975 : Int) * (122829911185155772744234446252686115087841853009674020843581647601569981950573 : Int) = (91768418708544406058671444393571480076666921024237548473121398203368314775 : Int) * 5617248467163335662189321 * 21866561876901248950978087273125154124136424583641413 := rfl
  have hBridge23 : ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH3) = N3.frac (91768418708544406058671444393571480076666921024237548473121398203368314775) (122829911185155772744234446252686115087841853009674020843581647601569981950573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122829911185155772744234446252686115087841853009674020843581647601569981950573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614149555925778863721172231263430575439209265048370104217908238007849909752865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122829911185155772744234446252686115087841853009674020843581647601569981950573 + (91768418708544406058671444393571480076666921024237548473121398203368314775 : Int) * 5) * (614149555925778863721172231263430575439209265048370104217908238007849909752865 : Int) = (123288753278698494774527803474653972488225187614795208585947254592586823524448 : Int) * 5 * 122829911185155772744234446252686115087841853009674020843581647601569981950573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH3)) = N3.frac (123288753278698494774527803474653972488225187614795208585947254592586823524448) (614149555925778863721172231263430575439209265048370104217908238007849909752865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614149555925778863721172231263430575439209265048370104217908238007849909752865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614149555925778863721172231263430575439209265048370104217908238007849909752865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123288753278698494774527803474653972488225187614795208585947254592586823524448 : Int) * 614149555925778863721172231263430575439209265048370104217908238007849909752865 = (123288753278698494774527803474653972488225187614795208585947254592586823524448 : Int) * 614149555925778863721172231263430575439209265048370104217908238007849909752865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH3)) = q11EdgeS002G010082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 2 3 q11EdgeS002G010082P00LogH3 q11EdgeS002G010082P00LogH2 q11EdgeS002G010082P00LogH3_exact hBridge32
theorem q11EdgeS002G010082P00LogH1_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 1 5 = q11EdgeS002G010082P00LogH1 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH1 = N3.frac (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467) (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P00LogH2 = N3.frac (123288753278698494774527803474653972488225187614795208585947254592586823524448) (614149555925778863721172231263430575439209265048370104217908238007849909752865) := rfl
  have hInt19 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (614149555925778863721172231263430575439209265048370104217908238007849909752865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29258191304780085410569 : Int) * (123288753278698494774527803474653972488225187614795208585947254592586823524448 : Int) * (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) = (3607205929155993545969932480506491664920676615578653649588842675032120520930623568053040565689090912 : Int) * 5617248467163335662189321 * 614149555925778863721172231263430575439209265048370104217908238007849909752865 := rfl
  have hBridge23 : ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH2) = N3.frac (3607205929155993545969932480506491664920676615578653649588842675032120520930623568053040565689090912) (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 + (3607205929155993545969932480506491664920676615578653649588842675032120520930623568053040565689090912 : Int) * 3) * (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) = (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467 : Int) * 3 * 3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH2)) = N3.frac (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467) (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467 : Int) * 3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 = (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467 : Int) * 3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH2)) = q11EdgeS002G010082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 1 4 q11EdgeS002G010082P00LogH2 q11EdgeS002G010082P00LogH1 q11EdgeS002G010082P00LogH2_exact hBridge32
theorem q11EdgeS002G010082P00LogH0_exact : hsum (q11EdgeS002G010082P00LogY ^ 2) 0 6 = q11EdgeS002G010082P00LogH0 := by
  have hBridge1 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt2 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge6 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge8 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P00LogH0 = N3.frac (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188) (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P00LogH1 = N3.frac (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467) (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665) := rfl
  have hInt19 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29258191304780085410569 : Int) * (1153550756473530864352360316865974726036524567685772578583792447394341970633021824182040911877673142467 : Int) * (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) = (33750808712676350557045667073702150706872242322152810224714983951838513251871999101934055691417751366020782309013754124533723 : Int) * 5617248467163335662189321 * 3449830651633124612419171153156404703114811673210581774802610814157929550336273601841963613935952154665 := rfl
  have hBridge23 : ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH1) = N3.frac (33750808712676350557045667073702150706872242322152810224714983951838513251871999101934055691417751366020782309013754124533723) (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 + (33750808712676350557045667073702150706872242322152810224714983951838513251871999101934055691417751366020782309013754124533723 : Int) * 1) * (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) = (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188 : Int) * 1 * 19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH1)) = N3.frac (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188) (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188 : Int) * 19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 = (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188 : Int) * 19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P00LogY ^ 2) * q11EdgeS002G010082P00LogH1)) = q11EdgeS002G010082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 0 5 q11EdgeS002G010082P00LogH1 q11EdgeS002G010082P00LogH0 q11EdgeS002G010082P00LogH1_exact hBridge32
theorem q11EdgeS002G010082P00LogP0_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P00LogP0 := by
  have hBridge1 : q11EdgeS002G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P00LogP1_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P00LogP1 := by
  have hBridge1 : q11EdgeS002G010082P00LogP1 = N3.frac (29258191304780085410569) (5617248467163335662189321) := rfl
  have hBridge2 : q11EdgeS002G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt4 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge8 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge10 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29258191304780085410569 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 1 * 5617248467163335662189321 := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogP0 * (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29258191304780085410569 : Int) * 5617248467163335662189321 = (29258191304780085410569 : Int) * 5617248467163335662189321 := rfl
  have hBridge19 : (q11EdgeS002G010082P00LogP0 * (q11EdgeS002G010082P00LogY ^ 2)) = q11EdgeS002G010082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 0 q11EdgeS002G010082P00LogP0 q11EdgeS002G010082P00LogP1 q11EdgeS002G010082P00LogP0_exact hBridge19
theorem q11EdgeS002G010082P00LogP2_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P00LogP2 := by
  have hBridge1 : q11EdgeS002G010082P00LogP2 = N3.frac (856041758427108996768382904231734605296903761) (31553480341848844085105465040584637985766846441041) := rfl
  have hBridge2 : q11EdgeS002G010082P00LogP1 = N3.frac (29258191304780085410569) (5617248467163335662189321) := rfl
  have hBridge3 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt4 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge8 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge10 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge9.trans hBridge8
  have hInt11 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31553480341848844085105465040584637985766846441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29258191304780085410569 : Int) * (29258191304780085410569 : Int) * (31553480341848844085105465040584637985766846441041 : Int) = (856041758427108996768382904231734605296903761 : Int) * 5617248467163335662189321 * 5617248467163335662189321 := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogP1 * (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (856041758427108996768382904231734605296903761) (31553480341848844085105465040584637985766846441041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31553480341848844085105465040584637985766846441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31553480341848844085105465040584637985766846441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (856041758427108996768382904231734605296903761 : Int) * 31553480341848844085105465040584637985766846441041 = (856041758427108996768382904231734605296903761 : Int) * 31553480341848844085105465040584637985766846441041 := rfl
  have hBridge19 : (q11EdgeS002G010082P00LogP1 * (q11EdgeS002G010082P00LogY ^ 2)) = q11EdgeS002G010082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 1 q11EdgeS002G010082P00LogP1 q11EdgeS002G010082P00LogP2 q11EdgeS002G010082P00LogP1_exact hBridge19
theorem q11EdgeS002G010082P00LogP3_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P00LogP3 := by
  have hBridge1 : q11EdgeS002G010082P00LogP3 = N3.frac (25046233532940694853695684828138979901579555255307174676544165250009) (177243739083918863988794294736920800992556786449746061823350140839206323161) := rfl
  have hBridge2 : q11EdgeS002G010082P00LogP2 = N3.frac (856041758427108996768382904231734605296903761) (31553480341848844085105465040584637985766846441041) := rfl
  have hBridge3 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt4 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge8 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge10 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge9.trans hBridge8
  have hInt11 : (31553480341848844085105465040584637985766846441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177243739083918863988794294736920800992556786449746061823350140839206323161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (856041758427108996768382904231734605296903761 : Int) * (29258191304780085410569 : Int) * (177243739083918863988794294736920800992556786449746061823350140839206323161 : Int) = (25046233532940694853695684828138979901579555255307174676544165250009 : Int) * 31553480341848844085105465040584637985766846441041 * 5617248467163335662189321 := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogP2 * (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (25046233532940694853695684828138979901579555255307174676544165250009) (177243739083918863988794294736920800992556786449746061823350140839206323161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177243739083918863988794294736920800992556786449746061823350140839206323161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177243739083918863988794294736920800992556786449746061823350140839206323161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25046233532940694853695684828138979901579555255307174676544165250009 : Int) * 177243739083918863988794294736920800992556786449746061823350140839206323161 = (25046233532940694853695684828138979901579555255307174676544165250009 : Int) * 177243739083918863988794294736920800992556786449746061823350140839206323161 := rfl
  have hBridge19 : (q11EdgeS002G010082P00LogP2 * (q11EdgeS002G010082P00LogY ^ 2)) = q11EdgeS002G010082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 2 q11EdgeS002G010082P00LogP2 q11EdgeS002G010082P00LogP3 q11EdgeS002G010082P00LogP2_exact hBridge19
theorem q11EdgeS002G010082P00LogP4_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P00LogP4 := by
  have hBridge1 : q11EdgeS002G010082P00LogP4 = N3.frac (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121) (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681) := rfl
  have hBridge2 : q11EdgeS002G010082P00LogP3 = N3.frac (25046233532940694853695684828138979901579555255307174676544165250009) (177243739083918863988794294736920800992556786449746061823350140839206323161) := rfl
  have hBridge3 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt4 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge8 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge10 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge9.trans hBridge8
  have hInt11 : (177243739083918863988794294736920800992556786449746061823350140839206323161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25046233532940694853695684828138979901579555255307174676544165250009 : Int) * (29258191304780085410569 : Int) * (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 : Int) = (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121 : Int) * 177243739083918863988794294736920800992556786449746061823350140839206323161 * 5617248467163335662189321 := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogP3 * (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121) (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121 : Int) * 995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 = (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121 : Int) * 995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 := rfl
  have hBridge19 : (q11EdgeS002G010082P00LogP3 * (q11EdgeS002G010082P00LogY ^ 2)) = q11EdgeS002G010082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 3 q11EdgeS002G010082P00LogP3 q11EdgeS002G010082P00LogP4 q11EdgeS002G010082P00LogP3_exact hBridge19
theorem q11EdgeS002G010082P00LogP5_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P00LogP5 := by
  have hBridge1 : q11EdgeS002G010082P00LogP5 = N3.frac (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849) (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601) := rfl
  have hBridge2 : q11EdgeS002G010082P00LogP4 = N3.frac (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121) (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681) := rfl
  have hBridge3 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt4 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge8 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge10 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge9.trans hBridge8
  have hInt11 : (995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (732807492170976837084867735431853979945968139775732404543026227463515664644850653295945121 : Int) * (29258191304780085410569 : Int) * (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 : Int) = (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849 : Int) * 995622121683441446585619380420318817637752286640860541068574549540528008755057316548907247889163681 * 5617248467163335662189321 := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogP4 * (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849) (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849 : Int) * 5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 = (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849 : Int) * 5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 := rfl
  have hBridge19 : (q11EdgeS002G010082P00LogP4 * (q11EdgeS002G010082P00LogY ^ 2)) = q11EdgeS002G010082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 4 q11EdgeS002G010082P00LogP4 q11EdgeS002G010082P00LogP5 q11EdgeS002G010082P00LogP4_exact hBridge19
theorem q11EdgeS002G010082P00LogP6_exact : (q11EdgeS002G010082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P00LogP6 := by
  have hBridge1 : q11EdgeS002G010082P00LogP6 = N3.frac (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081) (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921) := rfl
  have hBridge2 : q11EdgeS002G010082P00LogP5 = N3.frac (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849) (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601) := rfl
  have hBridge3 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hInt4 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge8 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge10 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge9.trans hBridge8
  have hInt11 : (5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21440621795514575009380137605905580873144334497514397597584925454597584212056361433364781717151483006778177383849 : Int) * (29258191304780085410569 : Int) * (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 : Int) = (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081 : Int) * 5592656836900219523652834487727056293316935252509593178682736543665994681491105830314594354522569199946257348540116179250601 * 5617248467163335662189321 := rfl
  have hBridge15 : (q11EdgeS002G010082P00LogP5 * (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081) (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081 : Int) * 31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 = (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081 : Int) * 31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 := rfl
  have hBridge19 : (q11EdgeS002G010082P00LogP5 * (q11EdgeS002G010082P00LogY ^ 2)) = q11EdgeS002G010082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00LogY ^ 2) 5 q11EdgeS002G010082P00LogP5 q11EdgeS002G010082P00LogP6 q11EdgeS002G010082P00LogP5_exact hBridge19
def q11EdgeS002G010082P00LogPositive : QI := ⟨((1683228594171 : Rat) / 1099511627776), ((1683228594173 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P00LogPositive_exact : logPos q11EdgeS002G010082P00LogArgument q11EdgeS002G010082P00LogK = q11EdgeS002G010082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P00LogArgument q11EdgeS002G010082P00LogK q11EdgeS002G010082P00LogDown q11EdgeS002G010082P00LogUp q11EdgeS002G010082P00LogY q11EdgeS002G010082P00LogH0 q11EdgeS002G010082P00LogP6 q11EdgeS002G010082P00LogPositive
    q11EdgeS002G010082P00LogDown_exact q11EdgeS002G010082P00LogUp_exact q11EdgeS002G010082P00LogY_exact q11EdgeS002G010082P00LogH0_exact q11EdgeS002G010082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00LogDown = N3.frac (1270561887363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P00LogUp = N3.frac (317640471841) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G010082P00LogY = N3.frac (171050259587) (2370073515139) := rfl
  have hBridge7 : q11EdgeS002G010082P00LogH0 = N3.frac (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188) (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465) := rfl
  have hBridge8 : q11EdgeS002G010082P00LogP6 = N3.frac (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081) (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1270561887363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270561887362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2370073515139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370073515138 rfl
  have hInt15 : (0 : Int) * 2370073515139 ≤ (171050259587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171050259587 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G010082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171050259587 : Int) * (19412306748571937000014117167047952207050052892267893174360397107754510084618553701142003494112120029179802495000516315227866188 : Int) * (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) = (3320480108525701765395824764088185267492681118724503272619931377973812960644012946456839316017139157074107231467228585418755232513500144356 : Int) * 2370073515139 * 19378555939859260649457071499974250056343180649945740364135682123802671571366681702040069438420702277813781712691502561103332465 := rfl
  have hBridge21 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0) = N3.frac (3320480108525701765395824764088185267492681118724503272619931377973812960644012946456839316017139157074107231467228585418755232513500144356) (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3320480108525701765395824764088185267492681118724503272619931377973812960644012946456839316017139157074107231467228585418755232513500144356 : Int) * (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) = (6640960217051403530791649528176370534985362237449006545239862755947625921288025892913678632034278314148214462934457170837510465027000288712 : Int) * 1 * 45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) = N3.frac (6640960217051403530791649528176370534985362237449006545239862755947625921288025892913678632034278314148214462934457170837510465027000288712) (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74456672518653133978461719889963058114230626318215907314717679735228684088078732441110251080695414287490353609922014081670607700923294370385141946917354011752019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171050259587 : Int) * (627313814186602921000910297740245897018196866506518189086947546497096029028690141496291970965134330840590222039610062963485357474500081 : Int) * (74456672518653133978461719889963058114230626318215907314717679735228684088078732441110251080695414287490353609922014081670607700923294370385141946917354011752019 : Int) = (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * 2370073515139 * 31415343044448307459055085535249484117724064785328932005536105991403884936148739012842635962669827939357926425481051927846525673256437913404765031921 := rfl
  have hBridge31 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) = N3.frac (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547) (74456672518653133978461719889963058114230626318215907314717679735228684088078732441110251080695414287490353609922014081670607700923294370385141946917354011752019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2370073515139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (171050259587 : Int) * (171050259587 : Int) * (5617248467163335662189321 : Int) = (29258191304780085410569 : Int) * 2370073515139 * 2370073515139 := rfl
  have hBridge36 : (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) = N3.frac (29258191304780085410569) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G010082P00LogY ^ 2) = (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogY) := pow_two q11EdgeS002G010082P00LogY
  have hBridge38 : (q11EdgeS002G010082P00LogY ^ 2) = N3.frac (29258191304780085410569) (5617248467163335662189321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5617248467163335662189321 - (29258191304780085410569 : Int) * 1) * (5617248467163335662189321 : Int) = (5587990275858555576778752 : Int) * 1 * 5617248467163335662189321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2)) = N3.frac (5587990275858555576778752) (5617248467163335662189321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74456672518653133978461719889963058114230626318215907314717679735228684088078732441110251080695414287490353609922014081670607700923294370385141946917354011752019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5617248467163335662189321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74068854963278336093613856269998150093196050672747096701781171740138585057333528883098401020127878750324394274730305572489486350305538298237325234669308585443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5587990275858555576778752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * 5617248467163335662189321 * (74068854963278336093613856269998150093196050672747096701781171740138585057333528883098401020127878750324394274730305572489486350305538298237325234669308585443328 : Int) = (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * 74456672518653133978461719889963058114230626318215907314717679735228684088078732441110251080695414287490353609922014081670607700923294370385141946917354011752019 * (5587990275858555576778752 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))) = N3.frac (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547) (74068854963278336093613856269998150093196050672747096701781171740138585057333528883098401020127878750324394274730305572489486350305538298237325234669308585443328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74068854963278336093613856269998150093196050672747096701781171740138585057333528883098401020127878750324394274730305572489486350305538298237325234669308585443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * (37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 : Int) = (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * 1 * 74068854963278336093613856269998150093196050672747096701781171740138585057333528883098401020127878750324394274730305572489486350305538298237325234669308585443328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2)))) = N3.frac (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547) (37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G010082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G010082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G010082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G010082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((317640471841 : Int) * 1099511627776 - (1270561887363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G010082P00LogUp - q11EdgeS002G010082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270561887363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1270561887363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1270561887363 : Int) = (1 : Int) * 1099511627776 * (1270561887363 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G010082P00LogUp - q11EdgeS002G010082P00LogDown) / q11EdgeS002G010082P00LogDown) = N3.frac (1) (1270561887363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6640960217051403530791649528176370534985362237449006545239862755947625921288025892913678632034278314148214462934457170837510465027000288712 : Int) * 37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 - (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * 45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635) * (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) = (6184936852541003655082958946345001398184763361355436274984730209004025028779365103437892874246913091657757959290160176575473411122716052728806697808659739406346119 : Int) * 45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 * 37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) = N3.frac (6184936852541003655082958946345001398184763361355436274984730209004025028779365103437892874246913091657757959290160176575473411122716052728806697808659739406346119) (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G010082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6184936852541003655082958946345001398184763361355436274984730209004025028779365103437892874246913091657757959290160176575473411122716052728806697808659739406346119 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920) * (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 : Int) = (6244978964360368419077649346553087980607934276665647767909111366956163532892349412587613297009631684206687243318815598624061870023113988766883617966211730052156648747641134770903 : Int) * 42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogK : Rat) * L2.lo)) = N3.frac (6244978964360368419077649346553087980607934276665647767909111366956163532892349412587613297009631684206687243318815598624061870023113988766883617966211730052156648747641134770903) (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6640960217051403530791649528176370534985362237449006545239862755947625921288025892913678632034278314148214462934457170837510465027000288712 : Int) * 37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 + (107302190759129512894898160291770520182174243278609922070859528341781028307024336173528502231530094216608497396169269866161584898286729588102526547 : Int) * 45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635) * (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) = (6184936852541251523143612535519788612935037351257057097486703797924008714289834617613282100463473942497912793807800542204458562136106885989921740154008256242669689 : Int) * 45928602194699985768400341521824826179022650967128587534446893978698522792748176003860258801345399548287093755857585243689796309529527687635 * 37034427481639168046806928134999075046598025336373548350890585870069292528666764441549200510063939375162197137365152786244743175152769149118662617334654292721664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) = N3.frac (6184936852541251523143612535519788612935037351257057097486703797924008714289834617613282100463473942497912793807800542204458562136106885989921740154008256242669689) (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270561887363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6184936852541251523143612535519788612935037351257057097486703797924008714289834617613282100463473942497912793807800542204458562136106885989921740154008256242669689 : Int) * 1270561887363 + (1 : Int) * 42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920) * (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) = (6184936852574917544583993167141240542035234641698407399719798633889810985536732021523829556787780166507448734391898033916508761526857583038383532506386936321169529 : Int) * 42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 * 1270561887363 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogUp - q11EdgeS002G010082P00LogDown) / q11EdgeS002G010082P00LogDown)) = N3.frac (6184936852574917544583993167141240542035234641698407399719798633889810985536732021523829556787780166507448734391898033916508761526857583038383532506386936321169529) (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G010082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6184936852574917544583993167141240542035234641698407399719798633889810985536732021523829556787780166507448734391898033916508761526857583038383532506386936321169529 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920) * (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 : Int) = (6244978964363602699624465576209195465619854755899849102680526110705096261988564104841278910973911555261305070570248547432508756638052251062206245170375290313815080816088538813737 : Int) * 42774763741293239094062001995923931678820719263511448345278626679930032870610112929989326589123849978312337693656751468112678367301448367232055323021525708093521920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogUp - q11EdgeS002G010082P00LogDown) / q11EdgeS002G010082P00LogDown)) + ((q11EdgeS002G010082P00LogK : Rat) * L2.hi)) = N3.frac (6244978964363602699624465576209195465619854755899849102680526110705096261988564104841278910973911555261305070570248547432508756638052251062206245170375290313815080816088538813737) (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683228594171 : Int) * 4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 ≤ (6244978964360368419077649346553087980607934276665647767909111366956163532892349412587613297009631684206687243318815598624061870023113988766883617966211730052156648747641134770903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2953183409033776688472811118407027219427983851021408420728490212332846003606829317397951535351974807273216496189877911865949953242071166425266781167868305427975932251350371401728 rfl
  have hInt114 : (6244978964360368419077649346553087980607934276665647767909111366956163532892349412587613297009631684206687243318815598624061870023113988766883617966211730052156648747641134770903 : Int) * 1099511627776 < ((1683228594171 : Int)+1) * 4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126135948007891163362630661294580644839433986456413725236954989534260707838989863089616994647171652145303257614972806452291010436426945989289276096605200364024067748649628598271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogK : Rat) * L2.lo))) = N3.frac (1683228594171) 1099511627776 := root129_rdn_cert (1683228594171 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683228594173 : Int)-1) * 4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 < (6244978964363602699624465576209195465619854755899849102680526110705096261988564104841278910973911555261305070570248547432508756638052251062206245170375290313815080816088538813737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2429993120706272880159154884179628241827281539373720048557990641766792891955787249574180348247061390666110315280143113977784283638600922345406751742925924530499800429324939558911 rfl
  have hInt118 : (6244978964363602699624465576209195465619854755899849102680526110705096261988564104841278910973911555261305070570248547432508756638052251062206245170375290313815080816088538813737 : Int) * 1099511627776 ≤ (1683228594173 : Int) * 4079319357041667851835441779701607864267417837477822145965445201867106711445819180487568529999146459418519753804850718318240963678498112414556057264473505792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1649326236335394971676286895521979622440136298104102097407454560100313819490031930913388181752085068752409438524707604340456680039897190069149305521547581261500199570675060441088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogUp - q11EdgeS002G010082P00LogDown) / q11EdgeS002G010082P00LogDown)) + ((q11EdgeS002G010082P00LogK : Rat) * L2.hi))) = N3.frac (1683228594173) 1099511627776 := root129_rup_cert (1683228594173 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G010082P00LogPositive.lo = N3.frac (1683228594171) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G010082P00LogPositive.hi = N3.frac (1683228594173) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683228594171 : Int) * 1099511627776 = (1683228594171 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogK : Rat) * L2.lo))) = q11EdgeS002G010082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683228594173 : Int) * 1099511627776 = (1683228594173 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P00LogY * q11EdgeS002G010082P00LogP6) / ((1 : Rat) - (q11EdgeS002G010082P00LogY ^ 2))))) + ((q11EdgeS002G010082P00LogUp - q11EdgeS002G010082P00LogDown) / q11EdgeS002G010082P00LogDown)) + ((q11EdgeS002G010082P00LogK : Rat) * L2.hi))) = q11EdgeS002G010082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G010082P00LogValue : QI := ⟨((1683228594171 : Rat) / 1099511627776), ((1683228594173 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P00LogValue_exact : logI q11EdgeS002G010082P00LogArgument = q11EdgeS002G010082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P00LogArgument q11EdgeS002G010082P00LogK q11EdgeS002G010082P00LogPositive q11EdgeS002G010082P00LogValue q11EdgeS002G010082P00LogK_exact q11EdgeS002G010082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00LogArgument = N3.frac (298692479116513790489370667899582603441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (298692479116513790489370667899582603441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298692479116513790489370667899582603440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P00LogPositive.lo = N3.frac (1683228594171) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P00LogPositive.hi = N3.frac (1683228594173) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082P00LogValue.lo = N3.frac (1683228594171) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P00LogValue.hi = N3.frac (1683228594173) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1683228594171 : Int) * 1099511627776 = (1683228594171 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P00LogPositive.lo = q11EdgeS002G010082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1683228594173 : Int) * 1099511627776 = (1683228594173 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082P00LogPositive.hi = q11EdgeS002G010082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P00AtanMagnitude : Rat := ((1915080516059523919 : Rat) / 141520626000000000)
def q11EdgeS002G010082P00AtanReduced : Rat := ((141520626000000000 : Rat) / 1915080516059523919)
def q11EdgeS002G010082P00AtanRatio : Rat := ((141520626000000000 : Rat) / 1915080516059523919)
def q11EdgeS002G010082P00AtanDown : Rat := ((1269558027 : Rat) / 17179869184)
def q11EdgeS002G010082P00AtanUp : Rat := ((81251713729 : Rat) / 1099511627776)
def q11EdgeS002G010082P00AtanIndex : Nat := 0
theorem q11EdgeS002G010082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P00AtanArgument = q11EdgeS002G010082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P00AtanArgument = N3.frac (1915080516059523919) (141520626000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141520626000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141520625999999999 rfl
  have hInt5 : (0 : Int) * 141520626000000000 ≤ (1915080516059523919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1915080516059523919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P00AtanMagnitude = N3.frac (1915080516059523919) (141520626000000000) := rfl
  have hInt8 : (141520626000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141520626000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1915080516059523919 : Int) * 141520626000000000 = (1915080516059523919 : Int) * 141520626000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P00AtanArgument = q11EdgeS002G010082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P00AtanMagnitude = q11EdgeS002G010082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P00AtanMagnitude = N3.frac (1915080516059523919) (141520626000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141520626000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141520625999999999 rfl
  have hInt5 : (1 : Int) * 141520626000000000 < (1915080516059523919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1773559890059523918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141520626000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141520626000000000 * (1915080516059523919 : Int) = (141520626000000000 : Int) * 1 * (1915080516059523919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P00AtanMagnitude) = N3.frac (141520626000000000) (1915080516059523919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P00AtanReduced = N3.frac (141520626000000000) (1915080516059523919) := rfl
  have hInt14 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141520626000000000 : Int) * 1915080516059523919 = (141520626000000000 : Int) * 1915080516059523919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P00AtanMagnitude) = q11EdgeS002G010082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P00AtanIndex_exact : atIdx q11EdgeS002G010082P00AtanReduced = q11EdgeS002G010082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P00AtanReduced = N3.frac (141520626000000000) (1915080516059523919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1915080516059523919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915080516059523918 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141520626000000000 : Int) * 8 < (1 : Int) * 1915080516059523919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782915508059523918 rfl
  have hBridge13 : q11EdgeS002G010082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P00AtanIndex]
theorem q11EdgeS002G010082P00AtanRatio_exact : (q11EdgeS002G010082P00AtanReduced - (q11EdgeS002G010082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P00AtanReduced * ((q11EdgeS002G010082P00AtanIndex : Rat) / 4)) = q11EdgeS002G010082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P00AtanReduced = N3.frac (141520626000000000) (1915080516059523919) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141520626000000000 : Int) * 1 - (0 : Int) * 1915080516059523919) * (1915080516059523919 : Int) = (141520626000000000 : Int) * 1915080516059523919 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P00AtanReduced - ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (141520626000000000) (1915080516059523919) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141520626000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1915080516059523919 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P00AtanReduced * ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P00AtanReduced * ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141520626000000000 : Int) * 1 * (1915080516059523919 : Int) = (141520626000000000 : Int) * 1915080516059523919 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P00AtanReduced - ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P00AtanReduced * ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141520626000000000) (1915080516059523919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P00AtanRatio = N3.frac (141520626000000000) (1915080516059523919) := rfl
  have hInt35 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1915080516059523919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141520626000000000 : Int) * 1915080516059523919 = (141520626000000000 : Int) * 1915080516059523919 := rfl
  have hBridge38 : ((q11EdgeS002G010082P00AtanReduced - ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P00AtanReduced * ((q11EdgeS002G010082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P00AtanDown_exact : rdn q11EdgeS002G010082P00AtanRatio = q11EdgeS002G010082P00AtanDown := by
  have hBridge1 : q11EdgeS002G010082P00AtanRatio = N3.frac (141520626000000000) (1915080516059523919) := rfl
  have hInt2 : 0 < (1915080516059523919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81251713728 : Int) * 1915080516059523919 ≤ (141520626000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199563701443339968 rfl
  have hInt4 : (141520626000000000 : Int) * 1099511627776 < ((81251713728 : Int)+1) * 1915080516059523919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1715516814616183950 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P00AtanRatio) = N3.frac (81251713728) 1099511627776 := root129_rdn_cert (81251713728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81251713728 : Int) * 17179869184 = (1269558027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P00AtanRatio) = q11EdgeS002G010082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P00AtanUp_exact : rup q11EdgeS002G010082P00AtanRatio = q11EdgeS002G010082P00AtanUp := by
  have hBridge1 : q11EdgeS002G010082P00AtanRatio = N3.frac (141520626000000000) (1915080516059523919) := rfl
  have hInt2 : 0 < (1915080516059523919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81251713729 : Int)-1) * 1915080516059523919 < (141520626000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199563701443339967 rfl
  have hInt4 : (141520626000000000 : Int) * 1099511627776 ≤ (81251713729 : Int) * 1915080516059523919 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1715516814616183951 rfl
  have hBridge5 : (rup q11EdgeS002G010082P00AtanRatio) = N3.frac (81251713729) 1099511627776 := root129_rup_cert (81251713729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P00AtanUp = N3.frac (81251713729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81251713729 : Int) * 1099511627776 = (81251713729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P00AtanRatio) = q11EdgeS002G010082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P00AtanH0 : Rat := ((860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397 : Rat) / (385 * 2 ^ 340))
def q11EdgeS002G010082P00AtanH1 : Rat := ((2912056331995812238688943868186713534280821032310245027205722126061488549588990640841 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS002G010082P00AtanH2 : Rat := ((1972058013911558521216437839360771645933204563551465085853761637 : Rat) / (385 * 2 ^ 204))
def q11EdgeS002G010082P00AtanH3 : Rat := ((954183342941756453839791632579844654132311 : Rat) / (77 * 2 ^ 136))
def q11EdgeS002G010082P00AtanH4 : Rat := ((3232120958717599889855 : Rat) / (99 * 2 ^ 68))
def q11EdgeS002G010082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P00AtanP1 : Rat := ((1611777583920132729 : Rat) / (1 * 2 ^ 68))
def q11EdgeS002G010082P00AtanP2 : Rat := ((2597826980027420501820272252976987441 : Rat) / (1 * 2 ^ 136))
def q11EdgeS002G010082P00AtanP3 : Rat := ((4187119293311130718750984433475649947931028931286056489 : Rat) / (1 * 2 ^ 204))
def q11EdgeS002G010082P00AtanP4 : Rat := ((6748705018158387838868436623378082140640818403209798763764078723871728481 : Rat) / (1 * 2 ^ 272))
def q11EdgeS002G010082P00AtanP5 : Rat := ((10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649 : Rat) / (1 * 2 ^ 340))
def q11EdgeS002G010082P00AtanP6 : Rat := ((17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS002G010082P00AtanH6_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 6 0 = q11EdgeS002G010082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P00AtanH5_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 5 1 = q11EdgeS002G010082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1611777583920132729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH6)) = q11EdgeS002G010082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P00AtanDown ^ 2) 5 0 q11EdgeS002G010082P00AtanH6 q11EdgeS002G010082P00AtanH5 q11EdgeS002G010082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b3c2d006dceeedb0 : q11EdgeS002G010082P00AtanH4 = N3.frac (3232120958717599889855) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanH4_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 4 2 = q11EdgeS002G010082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH4 = N3.frac (3232120958717599889855) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b3c2d006dceeedb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1611777583920132729 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1611777583920132729 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH5) = N3.frac (-1611777583920132729) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1611777583920132729 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3232120958717599889855 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH5)) = N3.frac (3232120958717599889855) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3232120958717599889855 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3232120958717599889855 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH5)) = q11EdgeS002G010082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P00AtanDown ^ 2) 4 1 q11EdgeS002G010082P00AtanH5 q11EdgeS002G010082P00AtanH4 q11EdgeS002G010082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a29ca27d04cf3a2e : q11EdgeS002G010082P00AtanH3 = N3.frac (954183342941756453839791632579844654132311) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanH3_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 3 3 = q11EdgeS002G010082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH3 = N3.frac (954183342941756453839791632579844654132311) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_a29ca27d04cf3a2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P00AtanH4 = N3.frac (3232120958717599889855) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b3c2d006dceeedb0
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1611777583920132729 : Int) * (3232120958717599889855 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-578828901086608467581608849716375618255 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH4) = N3.frac (-578828901086608467581608849716375618255) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-578828901086608467581608849716375618255 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (954183342941756453839791632579844654132311 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH4)) = N3.frac (954183342941756453839791632579844654132311) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (954183342941756453839791632579844654132311 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (954183342941756453839791632579844654132311 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH4)) = q11EdgeS002G010082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P00AtanDown ^ 2) 3 2 q11EdgeS002G010082P00AtanH4 q11EdgeS002G010082P00AtanH3 q11EdgeS002G010082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1019ff0eef14789 : q11EdgeS002G010082P00AtanH2 = N3.frac (1972058013911558521216437839360771645933204563551465085853761637) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanH2_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 2 4 = q11EdgeS002G010082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH2 = N3.frac (1972058013911558521216437839360771645933204563551465085853761637) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_b1019ff0eef14789
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P00AtanH3 = N3.frac (954183342941756453839791632579844654132311) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_a29ca27d04cf3a2e
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1611777583920132729 : Int) * (954183342941756453839791632579844654132311 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-1537931323103499650251891680708136074829904957787137447506719 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH3) = N3.frac (-1537931323103499650251891680708136074829904957787137447506719) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-1537931323103499650251891680708136074829904957787137447506719 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1972058013911558521216437839360771645933204563551465085853761637 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH3)) = N3.frac (1972058013911558521216437839360771645933204563551465085853761637) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1972058013911558521216437839360771645933204563551465085853761637 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1972058013911558521216437839360771645933204563551465085853761637 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH3)) = q11EdgeS002G010082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P00AtanDown ^ 2) 2 3 q11EdgeS002G010082P00AtanH3 q11EdgeS002G010082P00AtanH2 q11EdgeS002G010082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c560a2cc38f5d182 : q11EdgeS002G010082P00AtanH1 = N3.frac (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanH1_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 1 5 = q11EdgeS002G010082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH1 = N3.frac (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_c560a2cc38f5d182
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P00AtanH2 = N3.frac (1972058013911558521216437839360771645933204563551465085853761637) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_b1019ff0eef14789
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1611777583920132729 : Int) * (1972058013911558521216437839360771645933204563551465085853761637 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-3178518901012707291176046707364732137287042661003891558962126924136824360968317373 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH2) = N3.frac (-3178518901012707291176046707364732137287042661003891558962126924136824360968317373) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-3178518901012707291176046707364732137287042661003891558962126924136824360968317373 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH2)) = N3.frac (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH2)) = q11EdgeS002G010082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P00AtanDown ^ 2) 1 4 q11EdgeS002G010082P00AtanH2 q11EdgeS002G010082P00AtanH1 q11EdgeS002G010082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_031516897b2dba74 : q11EdgeS002G010082P00AtanH0 = N3.frac (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanH0_exact : hsum (-q11EdgeS002G010082P00AtanDown ^ 2) 0 6 = q11EdgeS002G010082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge8 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (-1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P00AtanH0 = N3.frac (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_031516897b2dba74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P00AtanH1 = N3.frac (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_c560a2cc38f5d182
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1611777583920132729 : Int) * (2912056331995812238688943868186713534280821032310245027205722126061488549588990640841 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-1564529039674511385318973922815036345519662124183872848302543661218162556035786153146632618005162728363 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH1) = N3.frac (-1564529039674511385318973922815036345519662124183872848302543661218162556035786153146632618005162728363) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-1564529039674511385318973922815036345519662124183872848302543661218162556035786153146632618005162728363 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH1)) = N3.frac (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P00AtanDown ^ 2)) * q11EdgeS002G010082P00AtanH1)) = q11EdgeS002G010082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P00AtanDown ^ 2) 0 5 q11EdgeS002G010082P00AtanH1 q11EdgeS002G010082P00AtanH0 q11EdgeS002G010082P00AtanH1_exact hBridge33
theorem q11EdgeS002G010082P00AtanP0_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f24b599290fb8f47 : q11EdgeS002G010082P00AtanP1 = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanP1_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP1 = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f24b599290fb8f47
  have hBridge2 : q11EdgeS002G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge10 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1611777583920132729 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00AtanP0 * (q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1611777583920132729 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1611777583920132729 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P00AtanP0 * (q11EdgeS002G010082P00AtanDown ^ 2)) = q11EdgeS002G010082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00AtanDown ^ 2) 0 q11EdgeS002G010082P00AtanP0 q11EdgeS002G010082P00AtanP1 q11EdgeS002G010082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df4bee14a7dfc0a6 : q11EdgeS002G010082P00AtanP2 = N3.frac (2597826980027420501820272252976987441) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanP2_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP2 = N3.frac (2597826980027420501820272252976987441) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_df4bee14a7dfc0a6
  have hBridge2 : q11EdgeS002G010082P00AtanP1 = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f24b599290fb8f47
  have hBridge3 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge10 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1611777583920132729 : Int) * (1611777583920132729 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2597826980027420501820272252976987441 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00AtanP1 * (q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (2597826980027420501820272252976987441) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2597826980027420501820272252976987441 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2597826980027420501820272252976987441 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P00AtanP1 * (q11EdgeS002G010082P00AtanDown ^ 2)) = q11EdgeS002G010082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00AtanDown ^ 2) 1 q11EdgeS002G010082P00AtanP1 q11EdgeS002G010082P00AtanP2 q11EdgeS002G010082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a8969ed228e95b9 : q11EdgeS002G010082P00AtanP3 = N3.frac (4187119293311130718750984433475649947931028931286056489) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanP3_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP3 = N3.frac (4187119293311130718750984433475649947931028931286056489) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8a8969ed228e95b9
  have hBridge2 : q11EdgeS002G010082P00AtanP2 = N3.frac (2597826980027420501820272252976987441) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_df4bee14a7dfc0a6
  have hBridge3 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge10 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2597826980027420501820272252976987441 : Int) * (1611777583920132729 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (4187119293311130718750984433475649947931028931286056489 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00AtanP2 * (q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (4187119293311130718750984433475649947931028931286056489) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4187119293311130718750984433475649947931028931286056489 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (4187119293311130718750984433475649947931028931286056489 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P00AtanP2 * (q11EdgeS002G010082P00AtanDown ^ 2)) = q11EdgeS002G010082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00AtanDown ^ 2) 2 q11EdgeS002G010082P00AtanP2 q11EdgeS002G010082P00AtanP3 q11EdgeS002G010082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d88ba22033fca4c : q11EdgeS002G010082P00AtanP4 = N3.frac (6748705018158387838868436623378082140640818403209798763764078723871728481) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanP4_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP4 = N3.frac (6748705018158387838868436623378082140640818403209798763764078723871728481) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_5d88ba22033fca4c
  have hBridge2 : q11EdgeS002G010082P00AtanP3 = N3.frac (4187119293311130718750984433475649947931028931286056489) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8a8969ed228e95b9
  have hBridge3 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge10 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4187119293311130718750984433475649947931028931286056489 : Int) * (1611777583920132729 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (6748705018158387838868436623378082140640818403209798763764078723871728481 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00AtanP3 * (q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (6748705018158387838868436623378082140640818403209798763764078723871728481) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6748705018158387838868436623378082140640818403209798763764078723871728481 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (6748705018158387838868436623378082140640818403209798763764078723871728481 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P00AtanP3 * (q11EdgeS002G010082P00AtanDown ^ 2)) = q11EdgeS002G010082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00AtanDown ^ 2) 3 q11EdgeS002G010082P00AtanP3 q11EdgeS002G010082P00AtanP4 q11EdgeS002G010082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1400674cad4f14a7 : q11EdgeS002G010082P00AtanP5 = N3.frac (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanP5_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP5 = N3.frac (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_1400674cad4f14a7
  have hBridge2 : q11EdgeS002G010082P00AtanP4 = N3.frac (6748705018158387838868436623378082140640818403209798763764078723871728481) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_5d88ba22033fca4c
  have hBridge3 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge10 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6748705018158387838868436623378082140640818403209798763764078723871728481 : Int) * (1611777583920132729 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00AtanP4 * (q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P00AtanP4 * (q11EdgeS002G010082P00AtanDown ^ 2)) = q11EdgeS002G010082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00AtanDown ^ 2) 4 q11EdgeS002G010082P00AtanP4 q11EdgeS002G010082P00AtanP5 q11EdgeS002G010082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f03ea24b11265fe7 : q11EdgeS002G010082P00AtanP6 = N3.frac (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanP6_exact : (q11EdgeS002G010082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P00AtanP6 = N3.frac (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_f03ea24b11265fe7
  have hBridge2 : q11EdgeS002G010082P00AtanP5 = N3.frac (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_1400674cad4f14a7
  have hBridge3 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1269558027 : Int) * (1269558027 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1611777583920132729 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P00AtanDown ^ 2) = (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanDown) := pow_two q11EdgeS002G010082P00AtanDown
  have hBridge10 : (q11EdgeS002G010082P00AtanDown ^ 2) = N3.frac (1611777583920132729) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10877411468757001827682034192235433390049944275921406939514909283826767001505372396169554649 : Int) * (1611777583920132729 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P00AtanP5 * (q11EdgeS002G010082P00AtanDown ^ 2)) = N3.frac (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P00AtanP5 * (q11EdgeS002G010082P00AtanDown ^ 2)) = q11EdgeS002G010082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P00AtanDown ^ 2) 5 q11EdgeS002G010082P00AtanP5 q11EdgeS002G010082P00AtanP6 q11EdgeS002G010082P00AtanP5_exact hBridge19
def q11EdgeS002G010082P00AtanSeries : QI := ⟨((4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Rat) / (5005 * 2 ^ 442)), ((4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS002G010082P00AtanShifted : QI := ⟨((4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Rat) / (5005 * 2 ^ 442)), ((4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS002G010082P00AtanPositive : QI := ⟨((1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217 : Rat) / (95462799072265625 * 2 ^ 442)), ((1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119 : Rat) / (95462799072265625 * 2 ^ 442))⟩
def q11EdgeS002G010082P00AtanValue : QI := ⟨((823002266309 : Rat) / 549755813888), ((411501133155 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e1af93b09b6fb5f3 : q11EdgeS002G010082P00AtanSeries.lo = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bfe92402cb7ab00 : q11EdgeS002G010082P00AtanSeries.hi = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanSeries_exact : atser q11EdgeS002G010082P00AtanRatio = q11EdgeS002G010082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P00AtanRatio q11EdgeS002G010082P00AtanDown q11EdgeS002G010082P00AtanUp q11EdgeS002G010082P00AtanH0 q11EdgeS002G010082P00AtanP6 q11EdgeS002G010082P00AtanSeries
    q11EdgeS002G010082P00AtanDown_exact q11EdgeS002G010082P00AtanUp_exact q11EdgeS002G010082P00AtanH0_exact q11EdgeS002G010082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00AtanDown = N3.frac (1269558027) (17179869184) := rfl
  have hBridge5 : q11EdgeS002G010082P00AtanUp = N3.frac (81251713729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P00AtanH0 = N3.frac (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_031516897b2dba74
  have hBridge7 : q11EdgeS002G010082P00AtanP6 = N3.frac (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_f03ea24b11265fe7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1269558027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269558027 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1269558027 : Int) * (860737196698780109679296304096036010731313854311156198088193260209841707848326177818491202291563576845397 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (1092755817206414189351291018576555496304997643997036906933667807426704244598231397563694854898135333364905099351719 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanH0) = N3.frac (1092755817206414189351291018576555496304997643997036906933667807426704244598231397563694854898135333364905099351719) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1269558027 : Int) * (17531967976418302719351209892447642061945095370013667047832260834725958923905445166555368661400394832899007121 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) = N3.frac (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) / (13 : Rat)) = N3.frac (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1092755817206414189351291018576555496304997643997036906933667807426704244598231397563694854898135333364905099351719 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanH0) - ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) / (13 : Rat))) = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1092755817206414189351291018576555496304997643997036906933667807426704244598231397563694854898135333364905099351719 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (22257850673568802927068256751118710656965227060281386100280839692284061497116440100208720224025116321076258170795710267 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (4192819674173332845638687057921634199963359670357628053153175537537433208858179245664336835028293054716044593270493287560368828264656827 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanH0) + ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) / (13 : Rat))) = N3.frac (4192819674173332845638687057921634199963359670357628053153175537537433208858179245664336835028293054716044593270493287560368828264656827) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81251713729 : Int) * 17179869184 - (1269558027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS002G010082P00AtanUp - q11EdgeS002G010082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((4192819674173332845638687057921634199963359670357628053153175537537433208858179245664336835028293054716044593270493287560368828264656827 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanH0) + ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P00AtanUp - q11EdgeS002G010082P00AtanDown)) = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P00AtanSeries.lo = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e1af93b09b6fb5f3
  have hBridge52 : q11EdgeS002G010082P00AtanSeries.hi = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4bfe92402cb7ab00
  have hInt53 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanH0) - ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) / (13 : Rat))) = q11EdgeS002G010082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanH0) + ((q11EdgeS002G010082P00AtanDown * q11EdgeS002G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P00AtanUp - q11EdgeS002G010082P00AtanDown)) = q11EdgeS002G010082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24d911418f35b263 : q11EdgeS002G010082P00AtanShifted.lo = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9460262cc14d8353 : q11EdgeS002G010082P00AtanShifted.hi = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanShifted_exact : atanS q11EdgeS002G010082P00AtanReduced = q11EdgeS002G010082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P00AtanReduced q11EdgeS002G010082P00AtanRatio q11EdgeS002G010082P00AtanIndex q11EdgeS002G010082P00AtanSeries q11EdgeS002G010082P00AtanShifted
    q11EdgeS002G010082P00AtanIndex_exact q11EdgeS002G010082P00AtanRatio_exact q11EdgeS002G010082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00AtanSeries.lo = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e1af93b09b6fb5f3
  have hBridge5 : q11EdgeS002G010082P00AtanSeries.hi = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4bfe92402cb7ab00
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P00AtanSeries.lo) = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P00AtanSeries.hi) = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P00AtanShifted.lo = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_24d911418f35b263
  have hBridge17 : q11EdgeS002G010082P00AtanShifted.hi = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9460262cc14d8353
  have hInt18 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P00AtanSeries.lo) = q11EdgeS002G010082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P00AtanSeries.hi) = q11EdgeS002G010082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f27a55981121012 : q11EdgeS002G010082P00AtanPositive.lo = N3.frac (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33b7d25831c4d8f8 : q11EdgeS002G010082P00AtanPositive.hi = N3.frac (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P00AtanPositive_exact : atanP q11EdgeS002G010082P00AtanMagnitude = q11EdgeS002G010082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P00AtanMagnitude q11EdgeS002G010082P00AtanReduced q11EdgeS002G010082P00AtanShifted q11EdgeS002G010082P00AtanPositive
    q11EdgeS002G010082P00AtanReduced_exact q11EdgeS002G010082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00AtanMagnitude = N3.frac (1915080516059523919) (141520626000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141520626000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141520625999999999 rfl
  have hInt7 : (1 : Int) * 141520626000000000 < (1915080516059523919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1773559890059523918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P00AtanShifted.lo = N3.frac (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_24d911418f35b263
  have hBridge24 : q11EdgeS002G010082P00AtanShifted.hi = N3.frac (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9460262cc14d8353
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (4192819674225029488197986967886545701786859968081708763125616592264303009176123011057113995744778554688712952655840069063263233082044347 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217 : Int) * 100000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P00AtanShifted.hi) = N3.frac (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (4192819674173315707093668409943380357405661308950422189928339120870135992611616186936984055369415894001472093930926058841577315567751237 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119 : Int) * 200000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P00AtanShifted.lo) = N3.frac (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P00AtanPositive.lo = N3.frac (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2f27a55981121012
  have hBridge46 : q11EdgeS002G010082P00AtanPositive.hi = N3.frac (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_33b7d25831c4d8f8
  have hInt47 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P00AtanShifted.hi) = q11EdgeS002G010082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P00AtanShifted.lo) = q11EdgeS002G010082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P00AtanValue_exact : atanI q11EdgeS002G010082P00AtanArgument = q11EdgeS002G010082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P00AtanArgument q11EdgeS002G010082P00AtanMagnitude q11EdgeS002G010082P00AtanPositive q11EdgeS002G010082P00AtanValue
    q11EdgeS002G010082P00AtanMagnitude_exact q11EdgeS002G010082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00AtanArgument = N3.frac (1915080516059523919) (141520626000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141520626000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141520625999999999 rfl
  have hInt7 : (0 : Int) * 141520626000000000 ≤ (1915080516059523919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1915080516059523919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P00AtanPositive.lo = N3.frac (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2f27a55981121012
  have hBridge10 : q11EdgeS002G010082P00AtanPositive.hi = N3.frac (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_33b7d25831c4d8f8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1646004532618 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) ≤ (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 275356691110845593367428696934204301450646664811313495883226857328078175871448764370209088852471333078135203209973503466151189475922052566653853499392 rfl
  have hInt13 : (1623018416857783998132549065953885386851996783571499560058986322635982426051752107444795581021269105598454874206804908329548296794245533276137504847217 : Int) * 1099511627776 < ((1646004532618 : Int)+1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 808800482254363654459912161787368662275866425989933532142417697435685858938485317138780903534342619138852532013606565049787533954477947433346146500607 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P00AtanPositive.lo) = N3.frac (1646004532618) 1099511627776 := root129_rdn_cert (1646004532618 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1646004532620 : Int)-1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) < (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 275716118410692162075379980237267336521844248118689961527043833162993972632786975315125385997388038962454411833524431395091770433869024564806726713343 rfl
  have hInt17 : (1623018416858770360234838720800035112907974587778347601520938542009097376565196271535602963595666727145206536104257510084912828318460149736576085183119 : Int) * 1099511627776 ≤ (1646004532620 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 808441054954517085751960878484305627204668842682557066498600721600770062177147106193864606389425913254533323390055637120846952996530975435193273286656 rfl
  have hBridge18 : (rup q11EdgeS002G010082P00AtanPositive.hi) = N3.frac (1646004532620) 1099511627776 := root129_rup_cert (1646004532620 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P00AtanValue.lo = N3.frac (823002266309) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G010082P00AtanValue.hi = N3.frac (411501133155) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646004532618 : Int) * 549755813888 = (823002266309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P00AtanPositive.lo) = q11EdgeS002G010082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646004532620 : Int) * 274877906944 = (411501133155 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P00AtanPositive.hi) = q11EdgeS002G010082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P00 : EV := ⟨⟨((-36519650141 : Rat) / 137438953472), ((-292157201125 : Rat) / 1099511627776)⟩, ⟨((1683228594171 : Rat) / 2199023255552), ((1683228594173 : Rat) / 2199023255552)⟩, ⟨((823002266309 : Rat) / 549755813888), ((411501133155 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G010082P00AtU_exact : edge q11EdgeS002G010082P00U q11EdgeS002G010082Y = q11EdgeS002G010082P00 := by
  refine q11Edge082_exact q11EdgeS002G010082P00U q11EdgeS002G010082Y q11EdgeS002G010082P00LogArgument q11EdgeS002G010082P00AtanArgument q11EdgeS002G010082P00LogValue q11EdgeS002G010082P00AtanValue q11EdgeS002G010082P00
    q11EdgeS002G010082P00LogArgument_exact q11EdgeS002G010082P00AtanArgument_exact q11EdgeS002G010082P00LogValue_exact q11EdgeS002G010082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P00U = N3.frac (17235724644535715271) (8038669054133645000) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (8038669054133645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038669054133644999 rfl
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (17235724644535715271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17235724644535715271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P00LogValue.lo = N3.frac (1683228594171) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P00LogValue.hi = N3.frac (1683228594173) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1683228594171 : Int) * (2199023255552 : Int) = (1683228594171 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) = N3.frac (1683228594171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1683228594173 : Int) * (2199023255552 : Int) = (1683228594173 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) = N3.frac (1683228594173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P00AtanValue.lo = N3.frac (823002266309) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G010082P00AtanValue.hi = N3.frac (411501133155) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1683228594171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515794661381 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) - (1 : Rat)) = N3.frac (-515794661381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17235724644535715271 : Int) * (-515794661381 : Int) * (17677220193726084550796247040000 : Int) = (-8890094756684455850166075649251 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) - (1 : Rat))) = N3.frac (-8890094756684455850166075649251) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (823002266309 : Int) * (6905164138174251777654784 : Int) = (1637884630230024226415625 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.lo) = N3.frac (1637884630230024226415625) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8890094756684455850166075649251 : Int) * 6905164138174251777654784 + (1637884630230024226415625 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (-4697110103295593830542075649251 : Int) * 17677220193726084550796247040000 * 6905164138174251777654784 := rfl
  have hBridge57 : ((q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.lo)) = N3.frac (-4697110103295593830542075649251) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1683228594173 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515794661379 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) - (1 : Rat)) = N3.frac (-515794661379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17235724644535715271 : Int) * (-515794661379 : Int) * (17677220193726084550796247040000 : Int) = (-8890094756649984400877004218709 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) - (1 : Rat))) = N3.frac (-8890094756649984400877004218709) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (411501133155 : Int) * (3452582069087125888827392 : Int) = (818942315116007180109375 : Int) * 1607733810826729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.hi) = N3.frac (818942315116007180109375) (3452582069087125888827392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8890094756649984400877004218709 : Int) * 3452582069087125888827392 + (818942315116007180109375 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (-4697110103256027638717004218709 : Int) * 17677220193726084550796247040000 * 3452582069087125888827392 := rfl
  have hBridge77 : ((q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.hi)) = N3.frac (-4697110103256027638717004218709) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-292157201128 : Int) * 17677220193726084550796247040000 ≤ (-4697110103295593830542075649251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4740933139051977447155615924224 rfl
  have hInt80 : (-4697110103295593830542075649251 : Int) * 1099511627776 < ((-292157201128 : Int)+1) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12936287054674107103640631115775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.lo))) = N3.frac (-292157201128) 1099511627776 := root129_rdn_cert (-292157201128 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-292157201125 : Int)-1) * 17677220193726084550796247040000 < (-4697110103256027638717004218709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12889980730081561188270463778815 rfl
  have hInt84 : (-4697110103256027638717004218709 : Int) * 1099511627776 ≤ (-292157201125 : Int) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4787239463644523362525783261184 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.hi))) = N3.frac (-292157201125) 1099511627776 := root129_rup_cert (-292157201125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P00.g.lo = N3.frac (-36519650141) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-292157201128 : Int) * 137438953472 = (-36519650141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.lo))) = q11EdgeS002G010082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P00.g.hi = N3.frac (-292157201125) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-292157201125 : Int) * 1099511627776 = (-292157201125 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P00AtanValue.hi))) = q11EdgeS002G010082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P00.l.lo = N3.frac (1683228594171) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1683228594171 : Int) * 2199023255552 = (1683228594171 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.lo) = q11EdgeS002G010082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P00.l.hi = N3.frac (1683228594173) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1683228594173 : Int) * 2199023255552 = (1683228594173 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P00LogValue.hi) = q11EdgeS002G010082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P00.a.lo = N3.frac (823002266309) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823002266309 : Int) * 549755813888 = (823002266309 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G010082P00AtanValue.lo = q11EdgeS002G010082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P00.a.hi = N3.frac (411501133155) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411501133155 : Int) * 274877906944 = (411501133155 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G010082P00AtanValue.hi = q11EdgeS002G010082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P00_exact : edge (q11EdgeS002G010082X - pinnedEdge 0) q11EdgeS002G010082Y = q11EdgeS002G010082P00 := by
  rw [q11EdgeS002G010082P00U_exact]
  exact q11EdgeS002G010082P00AtU_exact

end Li2Lean.P0.Q11Data
end
