/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082P07U : Rat := ((197557995270593042483 : Rat) / 158336539154177350625)
def q11EdgeS003G013082P07LogArgument : Rat := ((40738852116964013630466088435206642805289 : Rat) / 25070459631322337204074629195744187890625)
def q11EdgeS003G013082P07AtanArgument : Rat := ((197557995270593042483 : Rat) / 41348405309375000000)
theorem q11EdgeS003G013082P07U_exact : q11EdgeS003G013082X - pinnedEdge 7 = q11EdgeS003G013082P07U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (36 : Int) * 1266692313233418805000) * (158336539154177350625 : Int) = (197557995270593042483 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 7) = N3.frac (197557995270593042483) (158336539154177350625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P07U = N3.frac (197557995270593042483) (158336539154177350625) := rfl
  have hInt9 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197557995270593042483 : Int) * 158336539154177350625 = (197557995270593042483 : Int) * 158336539154177350625 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 7) = q11EdgeS003G013082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P07LogArgument_exact : q11EdgeS003G013082P07U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P07LogArgument := by
  have hBridge1 : q11EdgeS003G013082P07U = N3.frac (197557995270593042483) (158336539154177350625) := rfl
  have hInt2 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197557995270593042483 : Int) * (197557995270593042483 : Int) * (25070459631322337204074629195744187890625 : Int) = (39029161495335662941003197810206642805289 : Int) * 158336539154177350625 * 158336539154177350625 := rfl
  have hBridge6 : (q11EdgeS003G013082P07U * q11EdgeS003G013082P07U) = N3.frac (39029161495335662941003197810206642805289) (25070459631322337204074629195744187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07U ^ 2) = (q11EdgeS003G013082P07U * q11EdgeS003G013082P07U) := pow_two q11EdgeS003G013082P07U
  have hBridge8 : (q11EdgeS003G013082P07U ^ 2) = N3.frac (39029161495335662941003197810206642805289) (25070459631322337204074629195744187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39029161495335662941003197810206642805289 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 25070459631322337204074629195744187890625) * (25070459631322337204074629195744187890625 : Int) = (40738852116964013630466088435206642805289 : Int) * 25070459631322337204074629195744187890625 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P07U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P07LogArgument = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := rfl
  have hInt23 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40738852116964013630466088435206642805289 : Int) * 25070459631322337204074629195744187890625 = (40738852116964013630466088435206642805289 : Int) * 25070459631322337204074629195744187890625 := rfl
  have hBridge26 : ((q11EdgeS003G013082P07U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P07AtanArgument_exact : q11EdgeS003G013082P07U / q11EdgeS003G013082Y = q11EdgeS003G013082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P07U = N3.frac (197557995270593042483) (158336539154177350625) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41348405309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (197557995270593042483 : Int) * 253338462646683761 * (41348405309375000000 : Int) = (197557995270593042483 : Int) * 158336539154177350625 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P07U / q11EdgeS003G013082Y) = N3.frac (197557995270593042483) (41348405309375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P07AtanArgument = N3.frac (197557995270593042483) (41348405309375000000) := rfl
  have hInt10 : (41348405309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41348405309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197557995270593042483 : Int) * 41348405309375000000 = (197557995270593042483 : Int) * 41348405309375000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P07U / q11EdgeS003G013082Y) = q11EdgeS003G013082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P07LogK : Int := 1
def q11EdgeS003G013082P07LogDown : Rat := ((223334764617 : Rat) / 274877906944)
def q11EdgeS003G013082P07LogUp : Rat := ((893339058469 : Rat) / 1099511627776)
def q11EdgeS003G013082P07LogY : Rat := ((-51543142327 : Rat) / 498212671561)
theorem q11EdgeS003G013082P07LogK_exact : logRed q11EdgeS003G013082P07LogArgument = q11EdgeS003G013082P07LogK := by
  have hBridge1 : q11EdgeS003G013082P07LogArgument = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := rfl
  have hInt2 : (25070459631322337204074629195744187890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3235292648567127634547180535351390064734 : Int) * 40738852116964013630466088435206642805289 + (-5257267345845033396832954507703456518733 : Int) * 25070459631322337204074629195744187890625 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P07LogArgument.num = (40738852116964013630466088435206642805289 : Int) ∧ q11EdgeS003G013082P07LogArgument.den = (25070459631322337204074629195744187890625 : Nat) := N3.canonical hInt2 (3235292648567127634547180535351390064734) (-5257267345845033396832954507703456518733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40738852116964013630466088435206642805289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40738852116964013630466088435206642805289 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40738852116964013630466088435206642805289 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 25070459631322337204074629195744187890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25070459631322337204074629195744187890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25070459631322337204074629195744187890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40738852116964013630466088435206642805289 : Int) * 1 * (25070459631322337204074629195744187890625 : Int) = (40738852116964013630466088435206642805289 : Int) * 25070459631322337204074629195744187890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P07LogArgument / pow2z (0 : Int)) = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25070459631322337204074629195744187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25070459631322337204074629195744187890624 rfl
  have hInt41 : (4 : Int) * 25070459631322337204074629195744187890625 < (40738852116964013630466088435206642805289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21934717825602692075099748522643176853366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40738852116964013630466088435206642805289 : Int) - (Nat.log2 25070459631322337204074629195744187890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G013082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G013082P07LogDown_exact : rdn (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK) = q11EdgeS003G013082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogArgument = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := rfl
  have hInt10 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50140919262644674408149258391488375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40738852116964013630466088435206642805289 : Int) * 1 * (50140919262644674408149258391488375781250 : Int) = (40738852116964013630466088435206642805289 : Int) * 25070459631322337204074629195744187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK) = N3.frac (40738852116964013630466088435206642805289) (50140919262644674408149258391488375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50140919262644674408149258391488375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (893339058468 : Int) * 50140919262644674408149258391488375781250 ≤ (40738852116964013630466088435206642805289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37847930637546603096950772183058483982264 rfl
  have hInt18 : (40738852116964013630466088435206642805289 : Int) * 1099511627776 < ((893339058468 : Int)+1) * 50140919262644674408149258391488375781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12292988625098071311198486208429891798985 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK)) = N3.frac (893339058468) 1099511627776 := root129_rdn_cert (893339058468 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P07LogDown = N3.frac (223334764617) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (893339058468 : Int) * 274877906944 = (223334764617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK)) = q11EdgeS003G013082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P07LogUp_exact : rup (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK) = q11EdgeS003G013082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogArgument = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := rfl
  have hInt10 : (25070459631322337204074629195744187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50140919262644674408149258391488375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40738852116964013630466088435206642805289 : Int) * 1 * (50140919262644674408149258391488375781250 : Int) = (40738852116964013630466088435206642805289 : Int) * 25070459631322337204074629195744187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK) = N3.frac (40738852116964013630466088435206642805289) (50140919262644674408149258391488375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50140919262644674408149258391488375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((893339058469 : Int)-1) * 50140919262644674408149258391488375781250 < (40738852116964013630466088435206642805289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37847930637546603096950772183058483982263 rfl
  have hInt18 : (40738852116964013630466088435206642805289 : Int) * 1099511627776 ≤ (893339058469 : Int) * 50140919262644674408149258391488375781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12292988625098071311198486208429891798986 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK)) = N3.frac (893339058469) 1099511627776 := root129_rup_cert (893339058469 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P07LogUp = N3.frac (893339058469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (893339058469 : Int) * 1099511627776 = (893339058469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P07LogArgument / pow2z q11EdgeS003G013082P07LogK)) = q11EdgeS003G013082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P07LogY_exact : logCoordinate q11EdgeS003G013082P07LogDown = q11EdgeS003G013082P07LogY := by
  have hBridge1 : q11EdgeS003G013082P07LogDown = N3.frac (223334764617) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((223334764617 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-51543142327 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P07LogDown - (1 : Rat)) = N3.frac (-51543142327) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((223334764617 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (498212671561 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P07LogDown + (1 : Rat)) = N3.frac (498212671561) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51543142327 : Int) * 274877906944 * (498212671561 : Int) = (-51543142327 : Int) * 274877906944 * (498212671561 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P07LogDown - (1 : Rat)) / (q11EdgeS003G013082P07LogDown + (1 : Rat))) = N3.frac (-51543142327) (498212671561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P07LogDown = ((q11EdgeS003G013082P07LogDown - (1 : Rat)) / (q11EdgeS003G013082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P07LogDown = N3.frac (-51543142327) (498212671561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt23 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51543142327 : Int) * 498212671561 = (-51543142327 : Int) * 498212671561 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P07LogDown = q11EdgeS003G013082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P07LogH0 : Rat := ((3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228 : Rat) / 3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465)
def q11EdgeS003G013082P07LogH1 : Rat := ((4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947 : Rat) / 13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665)
def q11EdgeS003G013082P07LogH2 : Rat := ((10679652572302714143283121532519656149524095200344026923711612253333201248 : Rat) / 52989748000056441578939217104179569292954305126823731899746222641436895865)
def q11EdgeS003G013082P07LogH3 : Rat := ((6150721574783626513553998613452628115707332781135 : Rat) / 42696503516713293126423851926322127016223154105813)
def q11EdgeS003G013082P07LogH4 : Rat := ((2754284786831909850718292 : Rat) / 24573370744290936959495379)
def q11EdgeS003G013082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P07LogP1 : Rat := ((2656695520941378974929 : Rat) / 248215866103948858176721)
def q11EdgeS003G013082P07LogP2 : Rat := ((7058031090989985011518327610598374810555041 : Rat) / 61611116185733467714897333227016056300466311841)
def q11EdgeS003G013082P07LogP3 : Rat := ((18751039586098087618421052978917204382443922093589959066113567089 : Rat) / 15292856565672854712536570592836816534763147222748551774818534672853361)
def q11EdgeS003G013082P07LogP4 : Rat := ((49815802881381278080840799083848429084569014187176910832217348763870801206142490511681 : Rat) / 3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281)
def q11EdgeS003G013082P07LogP5 : Rat := ((132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649 : Rat) / 942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601)
def q11EdgeS003G013082P07LogP6 : Rat := ((351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921 : Rat) / 233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321)
theorem q11EdgeS003G013082P07LogH6_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 6 0 = q11EdgeS003G013082P07LogH6 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P07LogH5_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 5 1 = q11EdgeS003G013082P07LogH5 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656695520941378974929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 248215866103948858176721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH6)) = q11EdgeS003G013082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 5 0 q11EdgeS003G013082P07LogH6 q11EdgeS003G013082P07LogH5 q11EdgeS003G013082P07LogH6_exact hBridge32
theorem q11EdgeS003G013082P07LogH4_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 4 2 = q11EdgeS003G013082P07LogH4 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH4 = N3.frac (2754284786831909850718292) (24573370744290936959495379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2730374527143437439943931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656695520941378974929 : Int) * (1 : Int) * (2730374527143437439943931 : Int) = (2656695520941378974929 : Int) * 248215866103948858176721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH5) = N3.frac (2656695520941378974929) (2730374527143437439943931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2730374527143437439943931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24573370744290936959495379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2730374527143437439943931 + (2656695520941378974929 : Int) * 9) * (24573370744290936959495379 : Int) = (2754284786831909850718292 : Int) * 9 * 2730374527143437439943931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH5)) = N3.frac (2754284786831909850718292) (24573370744290936959495379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24573370744290936959495379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24573370744290936959495379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2754284786831909850718292 : Int) * 24573370744290936959495379 = (2754284786831909850718292 : Int) * 24573370744290936959495379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH5)) = q11EdgeS003G013082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 4 1 q11EdgeS003G013082P07LogH5 q11EdgeS003G013082P07LogH4 q11EdgeS003G013082P07LogH5_exact hBridge32
theorem q11EdgeS003G013082P07LogH3_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 3 3 = q11EdgeS003G013082P07LogH3 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH3 = N3.frac (6150721574783626513553998613452628115707332781135) (42696503516713293126423851926322127016223154105813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P07LogH4 = N3.frac (2754284786831909850718292) (24573370744290936959495379) := rfl
  have hInt19 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24573370744290936959495379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6099500502387613303774835989474589573746164872259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656695520941378974929 : Int) * (2754284786831909850718292 : Int) * (6099500502387613303774835989474589573746164872259 : Int) = (7317296056573315682737517711148363137309701268 : Int) * 248215866103948858176721 * 24573370744290936959495379 := rfl
  have hBridge23 : ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH4) = N3.frac (7317296056573315682737517711148363137309701268) (6099500502387613303774835989474589573746164872259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6099500502387613303774835989474589573746164872259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42696503516713293126423851926322127016223154105813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6099500502387613303774835989474589573746164872259 + (7317296056573315682737517711148363137309701268 : Int) * 7) * (42696503516713293126423851926322127016223154105813 : Int) = (6150721574783626513553998613452628115707332781135 : Int) * 7 * 6099500502387613303774835989474589573746164872259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH4)) = N3.frac (6150721574783626513553998613452628115707332781135) (42696503516713293126423851926322127016223154105813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42696503516713293126423851926322127016223154105813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42696503516713293126423851926322127016223154105813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6150721574783626513553998613452628115707332781135 : Int) * 42696503516713293126423851926322127016223154105813 = (6150721574783626513553998613452628115707332781135 : Int) * 42696503516713293126423851926322127016223154105813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH4)) = q11EdgeS003G013082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 3 2 q11EdgeS003G013082P07LogH4 q11EdgeS003G013082P07LogH3 q11EdgeS003G013082P07LogH4_exact hBridge32
theorem q11EdgeS003G013082P07LogH2_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 2 4 = q11EdgeS003G013082P07LogH2 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH2 = N3.frac (10679652572302714143283121532519656149524095200344026923711612253333201248) (52989748000056441578939217104179569292954305126823731899746222641436895865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P07LogH3 = N3.frac (6150721574783626513553998613452628115707332781135) (42696503516713293126423851926322127016223154105813) := rfl
  have hInt19 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42696503516713293126423851926322127016223154105813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10597949600011288315787843420835913858590861025364746379949244528287379173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656695520941378974929 : Int) * (6150721574783626513553998613452628115707332781135 : Int) * (10597949600011288315787843420835913858590861025364746379949244528287379173 : Int) = (16340594458285165499055622336748458186646834995856108752473545009164415 : Int) * 248215866103948858176721 * 42696503516713293126423851926322127016223154105813 := rfl
  have hBridge23 : ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH3) = N3.frac (16340594458285165499055622336748458186646834995856108752473545009164415) (10597949600011288315787843420835913858590861025364746379949244528287379173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10597949600011288315787843420835913858590861025364746379949244528287379173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52989748000056441578939217104179569292954305126823731899746222641436895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10597949600011288315787843420835913858590861025364746379949244528287379173 + (16340594458285165499055622336748458186646834995856108752473545009164415 : Int) * 5) * (52989748000056441578939217104179569292954305126823731899746222641436895865 : Int) = (10679652572302714143283121532519656149524095200344026923711612253333201248 : Int) * 5 * 10597949600011288315787843420835913858590861025364746379949244528287379173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH3)) = N3.frac (10679652572302714143283121532519656149524095200344026923711612253333201248) (52989748000056441578939217104179569292954305126823731899746222641436895865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52989748000056441578939217104179569292954305126823731899746222641436895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52989748000056441578939217104179569292954305126823731899746222641436895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10679652572302714143283121532519656149524095200344026923711612253333201248 : Int) * 52989748000056441578939217104179569292954305126823731899746222641436895865 = (10679652572302714143283121532519656149524095200344026923711612253333201248 : Int) * 52989748000056441578939217104179569292954305126823731899746222641436895865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH3)) = q11EdgeS003G013082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 2 3 q11EdgeS003G013082P07LogH3 q11EdgeS003G013082P07LogH2 q11EdgeS003G013082P07LogH3_exact hBridge32
theorem q11EdgeS003G013082P07LogH1_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 1 5 = q11EdgeS003G013082P07LogH1 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH1 = N3.frac (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947) (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P07LogH2 = N3.frac (10679652572302714143283121532519656149524095200344026923711612253333201248) (52989748000056441578939217104179569292954305126823731899746222641436895865) := rfl
  have hInt19 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52989748000056441578939217104179569292954305126823731899746222641436895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656695520941378974929 : Int) * (10679652572302714143283121532519656149524095200344026923711612253333201248 : Int) * (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) = (28372585154046697139413094164348880183291795295390022677870090998999035649876733814324303511392 : Int) * 248215866103948858176721 * 52989748000056441578939217104179569292954305126823731899746222641436895865 := rfl
  have hBridge23 : ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH2) = N3.frac (28372585154046697139413094164348880183291795295390022677870090998999035649876733814324303511392) (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 + (28372585154046697139413094164348880183291795295390022677870090998999035649876733814324303511392 : Int) * 3) * (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) = (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947 : Int) * 3 * 13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH2)) = N3.frac (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947) (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947 : Int) * 13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 = (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947 : Int) * 13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH2)) = q11EdgeS003G013082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 1 4 q11EdgeS003G013082P07LogH2 q11EdgeS003G013082P07LogH1 q11EdgeS003G013082P07LogH2_exact hBridge32
theorem q11EdgeS003G013082P07LogH0_exact : hsum (q11EdgeS003G013082P07LogY ^ 2) 0 6 = q11EdgeS003G013082P07LogH0 := by
  have hBridge1 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt2 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge6 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge8 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P07LogH0 = N3.frac (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228) (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P07LogH1 = N3.frac (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947) (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665) := rfl
  have hInt19 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656695520941378974929 : Int) * (4412671316642047195497032237120471177924262190723715880005997986921423585626195102364004918230947 : Int) * (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) = (11723124122309424228664620884970568950722647081556912651266915972753050183255176206602584479556110394808803350944927763 : Int) * 248215866103948858176721 * 13152896194464001495072857428868366893222911186284977571984383687767273649928955105649041844158665 := rfl
  have hBridge23 : ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH1) = N3.frac (11723124122309424228664620884970568950722647081556912651266915972753050183255176206602584479556110394808803350944927763) (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 + (11723124122309424228664620884970568950722647081556912651266915972753050183255176206602584479556110394808803350944927763 : Int) * 1) * (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) = (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228 : Int) * 1 * 3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH1)) = N3.frac (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228) (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228 : Int) * 3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 = (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228 : Int) * 3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P07LogY ^ 2) * q11EdgeS003G013082P07LogH1)) = q11EdgeS003G013082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 0 5 q11EdgeS003G013082P07LogH1 q11EdgeS003G013082P07LogH0 q11EdgeS003G013082P07LogH1_exact hBridge32
theorem q11EdgeS003G013082P07LogP0_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P07LogP0 := by
  have hBridge1 : q11EdgeS003G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P07LogP1_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P07LogP1 := by
  have hBridge1 : q11EdgeS003G013082P07LogP1 = N3.frac (2656695520941378974929) (248215866103948858176721) := rfl
  have hBridge2 : q11EdgeS003G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt4 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge8 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge10 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2656695520941378974929 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 1 * 248215866103948858176721 := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogP0 * (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2656695520941378974929 : Int) * 248215866103948858176721 = (2656695520941378974929 : Int) * 248215866103948858176721 := rfl
  have hBridge19 : (q11EdgeS003G013082P07LogP0 * (q11EdgeS003G013082P07LogY ^ 2)) = q11EdgeS003G013082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 0 q11EdgeS003G013082P07LogP0 q11EdgeS003G013082P07LogP1 q11EdgeS003G013082P07LogP0_exact hBridge19
theorem q11EdgeS003G013082P07LogP2_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P07LogP2 := by
  have hBridge1 : q11EdgeS003G013082P07LogP2 = N3.frac (7058031090989985011518327610598374810555041) (61611116185733467714897333227016056300466311841) := rfl
  have hBridge2 : q11EdgeS003G013082P07LogP1 = N3.frac (2656695520941378974929) (248215866103948858176721) := rfl
  have hBridge3 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt4 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge8 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge10 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge9.trans hBridge8
  have hInt11 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61611116185733467714897333227016056300466311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2656695520941378974929 : Int) * (2656695520941378974929 : Int) * (61611116185733467714897333227016056300466311841 : Int) = (7058031090989985011518327610598374810555041 : Int) * 248215866103948858176721 * 248215866103948858176721 := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogP1 * (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (7058031090989985011518327610598374810555041) (61611116185733467714897333227016056300466311841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61611116185733467714897333227016056300466311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61611116185733467714897333227016056300466311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7058031090989985011518327610598374810555041 : Int) * 61611116185733467714897333227016056300466311841 = (7058031090989985011518327610598374810555041 : Int) * 61611116185733467714897333227016056300466311841 := rfl
  have hBridge19 : (q11EdgeS003G013082P07LogP1 * (q11EdgeS003G013082P07LogY ^ 2)) = q11EdgeS003G013082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 1 q11EdgeS003G013082P07LogP1 q11EdgeS003G013082P07LogP2 q11EdgeS003G013082P07LogP1_exact hBridge19
theorem q11EdgeS003G013082P07LogP3_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P07LogP3 := by
  have hBridge1 : q11EdgeS003G013082P07LogP3 = N3.frac (18751039586098087618421052978917204382443922093589959066113567089) (15292856565672854712536570592836816534763147222748551774818534672853361) := rfl
  have hBridge2 : q11EdgeS003G013082P07LogP2 = N3.frac (7058031090989985011518327610598374810555041) (61611116185733467714897333227016056300466311841) := rfl
  have hBridge3 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt4 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge8 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge10 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge9.trans hBridge8
  have hInt11 : (61611116185733467714897333227016056300466311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15292856565672854712536570592836816534763147222748551774818534672853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7058031090989985011518327610598374810555041 : Int) * (2656695520941378974929 : Int) * (15292856565672854712536570592836816534763147222748551774818534672853361 : Int) = (18751039586098087618421052978917204382443922093589959066113567089 : Int) * 61611116185733467714897333227016056300466311841 * 248215866103948858176721 := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogP2 * (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (18751039586098087618421052978917204382443922093589959066113567089) (15292856565672854712536570592836816534763147222748551774818534672853361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15292856565672854712536570592836816534763147222748551774818534672853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15292856565672854712536570592836816534763147222748551774818534672853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18751039586098087618421052978917204382443922093589959066113567089 : Int) * 15292856565672854712536570592836816534763147222748551774818534672853361 = (18751039586098087618421052978917204382443922093589959066113567089 : Int) * 15292856565672854712536570592836816534763147222748551774818534672853361 := rfl
  have hBridge19 : (q11EdgeS003G013082P07LogP2 * (q11EdgeS003G013082P07LogY ^ 2)) = q11EdgeS003G013082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 2 q11EdgeS003G013082P07LogP2 q11EdgeS003G013082P07LogP3 q11EdgeS003G013082P07LogP2_exact hBridge19
theorem q11EdgeS003G013082P07LogP4_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P07LogP4 := by
  have hBridge1 : q11EdgeS003G013082P07LogP4 = N3.frac (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681) (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281) := rfl
  have hBridge2 : q11EdgeS003G013082P07LogP3 = N3.frac (18751039586098087618421052978917204382443922093589959066113567089) (15292856565672854712536570592836816534763147222748551774818534672853361) := rfl
  have hBridge3 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt4 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge8 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge10 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge9.trans hBridge8
  have hInt11 : (15292856565672854712536570592836816534763147222748551774818534672853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18751039586098087618421052978917204382443922093589959066113567089 : Int) * (2656695520941378974929 : Int) * (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 : Int) = (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681 : Int) * 15292856565672854712536570592836816534763147222748551774818534672853361 * 248215866103948858176721 := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogP3 * (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681) (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681 : Int) * 3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 = (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681 : Int) * 3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 := rfl
  have hBridge19 : (q11EdgeS003G013082P07LogP3 * (q11EdgeS003G013082P07LogY ^ 2)) = q11EdgeS003G013082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 3 q11EdgeS003G013082P07LogP3 q11EdgeS003G013082P07LogP4 q11EdgeS003G013082P07LogP3_exact hBridge19
theorem q11EdgeS003G013082P07LogP5_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P07LogP5 := by
  have hBridge1 : q11EdgeS003G013082P07LogP5 = N3.frac (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649) (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601) := rfl
  have hBridge2 : q11EdgeS003G013082P07LogP4 = N3.frac (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681) (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281) := rfl
  have hBridge3 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt4 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge8 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge10 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge9.trans hBridge8
  have hInt11 : (3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49815802881381278080840799083848429084569014187176910832217348763870801206142490511681 : Int) * (2656695520941378974929 : Int) * (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 : Int) = (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649 : Int) * 3795929637651948483426510080481491166875299043660888188162881295170930346299842743333056809281 * 248215866103948858176721 := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogP4 * (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649) (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649 : Int) * 942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 = (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649 : Int) * 942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 := rfl
  have hBridge19 : (q11EdgeS003G013082P07LogP4 * (q11EdgeS003G013082P07LogY ^ 2)) = q11EdgeS003G013082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 4 q11EdgeS003G013082P07LogP4 q11EdgeS003G013082P07LogP5 q11EdgeS003G013082P07LogP4_exact hBridge19
theorem q11EdgeS003G013082P07LogP6_exact : (q11EdgeS003G013082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P07LogP6 := by
  have hBridge1 : q11EdgeS003G013082P07LogP6 = N3.frac (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921) (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321) := rfl
  have hBridge2 : q11EdgeS003G013082P07LogP5 = N3.frac (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649) (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601) := rfl
  have hBridge3 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hInt4 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge8 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge10 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge9.trans hBridge8
  have hInt11 : (942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132345420387064282340983780898634033744006677613927868882671960582862699510632131133657774905317368480645649 : Int) * (2656695520941378974929 : Int) * (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 : Int) = (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921 : Int) * 942209962679427150954192174806950664688458250997803536452431718456070544055407031859545582820393130764444883490947601 * 248215866103948858176721 := rfl
  have hBridge15 : (q11EdgeS003G013082P07LogP5 * (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921) (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921 : Int) * 233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 = (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921 : Int) * 233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 := rfl
  have hBridge19 : (q11EdgeS003G013082P07LogP5 * (q11EdgeS003G013082P07LogY ^ 2)) = q11EdgeS003G013082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07LogY ^ 2) 5 q11EdgeS003G013082P07LogP5 q11EdgeS003G013082P07LogP6 q11EdgeS003G013082P07LogP5_exact hBridge19
def q11EdgeS003G013082P07LogPositive : QI := ⟨((8340688855 : Rat) / 17179869184), ((533804086723 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P07LogPositive_exact : logPos q11EdgeS003G013082P07LogArgument q11EdgeS003G013082P07LogK = q11EdgeS003G013082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P07LogArgument q11EdgeS003G013082P07LogK q11EdgeS003G013082P07LogDown q11EdgeS003G013082P07LogUp q11EdgeS003G013082P07LogY q11EdgeS003G013082P07LogH0 q11EdgeS003G013082P07LogP6 q11EdgeS003G013082P07LogPositive
    q11EdgeS003G013082P07LogDown_exact q11EdgeS003G013082P07LogUp_exact q11EdgeS003G013082P07LogY_exact q11EdgeS003G013082P07LogH0_exact q11EdgeS003G013082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P07LogDown = N3.frac (223334764617) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G013082P07LogUp = N3.frac (893339058469) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P07LogY = N3.frac (-51543142327) (498212671561) := rfl
  have hBridge7 : q11EdgeS003G013082P07LogH0 = N3.frac (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228) (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465) := rfl
  have hBridge8 : q11EdgeS003G013082P07LogP6 = N3.frac (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921) (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (223334764617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223334764616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (498212671561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498212671560 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51543142327 : Int) * 1 < (0 : Int) * 498212671561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51543142326 rfl
  have hBridge16 : q11EdgeS003G013082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082P07LogY) = N3.frac (51543142327) (498212671561) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51543142327) (498212671561))
  have hInt18 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51543142327 : Int) * (3276480644806524502284940506591054622096230486788946166458942820423037485335240541599928028952218308493610324647078365228 : Int) * (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) = (-168880108206923425799485525239950209971737207070759145468134323395019423456290478544465654689240764957061349933361036223669291805556 : Int) * 498212671561 * 3264757520684215078056275885706084053145507839707389253807675904450284435151985365393325444472662198098801521296133437465 := rfl
  have hBridge22 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0) = N3.frac (-168880108206923425799485525239950209971737207070759145468134323395019423456290478544465654689240764957061349933361036223669291805556) (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168880108206923425799485525239950209971737207070759145468134323395019423456290478544465654689240764957061349933361036223669291805556 : Int) * (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) = (-337760216413846851598971050479900419943474414141518290936268646790038846912580957088931309378481529914122699866722072447338583611112 : Int) * 1 * 1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) = N3.frac (-337760216413846851598971050479900419943474414141518290936268646790038846912580957088931309378481529914122699866722072447338583611112) (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116517725854128941836559416567140556015345389405693670742674020664402213831772827003083322851088139873679196630457530460228200438426210467998017030327081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51543142327 : Int) * (351601485559417541027828875627846959675002204409251861033272392132223169389068556580509757347538539851379186777522455231703933921 : Int) * (116517725854128941836559416567140556015345389405693670742674020664402213831772827003083322851088139873679196630457530460228200438426210467998017030327081 : Int) = (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * 498212671561 * 233871461938243340441264896250683574482415972357030458284710975499616220271700250334780189509223569223522968760586069047487986717193408996321 := rfl
  have hBridge32 : ((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) = N3.frac (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167) (116517725854128941836559416567140556015345389405693670742674020664402213831772827003083322851088139873679196630457530460228200438426210467998017030327081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (498212671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51543142327 : Int) * (-51543142327 : Int) * (248215866103948858176721 : Int) = (2656695520941378974929 : Int) * 498212671561 * 498212671561 := rfl
  have hBridge37 : (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) = N3.frac (2656695520941378974929) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082P07LogY ^ 2) = (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogY) := pow_two q11EdgeS003G013082P07LogY
  have hBridge39 : (q11EdgeS003G013082P07LogY ^ 2) = N3.frac (2656695520941378974929) (248215866103948858176721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 248215866103948858176721 - (2656695520941378974929 : Int) * 1) * (248215866103948858176721 : Int) = (245559170583007479201792 : Int) * 1 * 248215866103948858176721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2)) = N3.frac (245559170583007479201792) (248215866103948858176721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (116517725854128941836559416567140556015345389405693670742674020664402213831772827003083322851088139873679196630457530460228200438426210467998017030327081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (248215866103948858176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (115270617338280465154733478001588370305169293366798724309243563579988425280200865455185049399084583921692424090412886970914468376887403466260687735488512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (245559170583007479201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * 248215866103948858176721 * (115270617338280465154733478001588370305169293366798724309243563579988425280200865455185049399084583921692424090412886970914468376887403466260687735488512 : Int) = (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * 116517725854128941836559416567140556015345389405693670742674020664402213831772827003083322851088139873679196630457530460228200438426210467998017030327081 * (245559170583007479201792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))) = N3.frac (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167) (115270617338280465154733478001588370305169293366798724309243563579988425280200865455185049399084583921692424090412886970914468376887403466260687735488512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (115270617338280465154733478001588370305169293366798724309243563579988425280200865455185049399084583921692424090412886970914468376887403466260687735488512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * (57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 : Int) = (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * 1 * 115270617338280465154733478001588370305169293366798724309243563579988425280200865455185049399084583921692424090412886970914468376887403466260687735488512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2)))) = N3.frac (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167) (57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G013082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G013082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((893339058469 : Int) * 274877906944 - (223334764617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G013082P07LogUp - q11EdgeS003G013082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (893339058468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (223334764617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (893339058468 : Int) = (1 : Int) * 1099511627776 * (223334764617 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082P07LogUp - q11EdgeS003G013082P07LogDown) / q11EdgeS003G013082P07LogDown) = N3.frac (1) (893339058468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337760216413846851598971050479900419943474414141518290936268646790038846912580957088931309378481529914122699866722072447338583611112 : Int) * 57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 - (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * 1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865) * (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) = (-13823353099774488610759037156573053132189463283338453861705348197446778511743709329263584479405456785861595730776840622548315623836264334694360866748081669 : Int) * 1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 * 57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) = N3.frac (-13823353099774488610759037156573053132189463283338453861705348197446778511743709329263584479405456785861595730776840622548315623836264334694360866748081669) (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13823353099774488610759037156573053132189463283338453861705348197446778511743709329263584479405456785861595730776840622548315623836264334694360866748081669 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680) * (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 : Int) = (3082142841260273923685629553652277361190299990797804066612414222086333425897055342379606708817216734722398787538100506237133463057570689395415233725226754963767678667531 : Int) * 66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogK : Rat) * L2.lo)) = N3.frac (3082142841260273923685629553652277361190299990797804066612414222086333425897055342379606708817216734722398787538100506237133463057570689395415233725226754963767678667531) (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337760216413846851598971050479900419943474414141518290936268646790038846912580957088931309378481529914122699866722072447338583611112 : Int) * 57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 + (18122645412573693532417745604286497327102868285904815628827584190230933822747790249789666857176412962677398851319356394446201628815906174167 : Int) * 1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865) * (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) = (-13823353099732625299855991924513168139843561474512846235964908073344186792264275872133037083928442655421518216833055831201767910565093608931796123485755899 : Int) * 1626543566378949510680735356120089628949242566286688156652064504044623177543406487965783425248642794544698520957237675298979977432865 * 57635308669140232577366739000794185152584646683399362154621781789994212640100432727592524699542291960846212045206443485457234188443701733130343867744256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) = N3.frac (-13823353099732625299855991924513168139843561474512846235964908073344186792264275872133037083928442655421518216833055831201767910565093608931796123485755899) (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (893339058468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13823353099732625299855991924513168139843561474512846235964908073344186792264275872133037083928442655421518216833055831201767910565093608931796123485755899 : Int) * 893339058468 + (1 : Int) * 66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680) * (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) = (-13823353099658108484676079462740272555291383358193638004859068736885827945376231965229650070741805243384592547809530206053064908646072957995977742572870139 : Int) * 66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 * 893339058468 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogUp - q11EdgeS003G013082P07LogDown) / q11EdgeS003G013082P07LogDown)) = N3.frac (-13823353099658108484676079462740272555291383358193638004859068736885827945376231965229650070741805243384592547809530206053064908646072957995977742572870139) (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13823353099658108484676079462740272555291383358193638004859068736885827945376231965229650070741805243384592547809530206053064908646072957995977742572870139 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680) * (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 : Int) = (3082142841271372797410521833787016049232457975406524191877298667990137902602231268778969055872934922271739278737143948363410250825210309120078608593892832148613178389749 : Int) * 66568781512856968626858583545917283851235266919326263288588157967443315599315999800369366027971347214777374912213442225703105487652475501765547167244615680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogUp - q11EdgeS003G013082P07LogDown) / q11EdgeS003G013082P07LogDown)) + ((q11EdgeS003G013082P07LogK : Rat) * L2.hi)) = N3.frac (3082142841271372797410521833787016049232457975406524191877298667990137902602231268778969055872934922271739278737143948363410250825210309120078608593892832148613178389749) (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (533804086720 : Int) * 6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 ≤ (3082142841260273923685629553652277361190299990797804066612414222086333425897055342379606708817216734722398787538100506237133463057570689395415233725226754963767678667531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5372927457493441077987564555760924893136353566235989628977421071079990319149067271309525274212183480998541391131435776444841930637648982652128919958488273633920528941056 rfl
  have hInt115 : (3082142841260273923685629553652277361190299990797804066612414222086333425897055342379606708817216734722398787538100506237133463057570689395415233725226754963767678667531 : Int) * 1099511627776 < ((533804086720 : Int)+1) * 6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975566262833647147077531683893357090356999983657033221878230590549049025573299042660026387085743156152926400636966535424121834282821779769054396009511726366079471058943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogK : Rat) * L2.lo))) = N3.frac (533804086720) 1099511627776 := root129_rdn_cert (533804086720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((533804086723 : Int)-1) * 6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 < (3082142841271372797410521833787016049232457975406524191877298667990137902602231268778969055872934922271739278737143948363410250825210309120078608593892832148613178389749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4879280732575851969060095570088153095039065840453664215501993441165767709515999503046967312720150000223262873995272613428837941610971693306491031324419312277989542068223 rfl
  have hInt119 : (3082142841271372797410521833787016049232457975406524191877298667990137902602231268778969055872934922271739278737143948363410250825210309120078608593892832148613178389749 : Int) * 1099511627776 ≤ (533804086723 : Int) * 6348493720327088225065096239654281983493353549893022850855651661629039344722366313969551661297926637151467791768402311868963764920470762421183315968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469212987751236256005000669566128888454287709439358635353658220463271635206366810922584348577776636928204917773129698440125823309499069114692284643580687722010457931776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogUp - q11EdgeS003G013082P07LogDown) / q11EdgeS003G013082P07LogDown)) + ((q11EdgeS003G013082P07LogK : Rat) * L2.hi))) = N3.frac (533804086723) 1099511627776 := root129_rup_cert (533804086723 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082P07LogPositive.lo = N3.frac (8340688855) (17179869184) := rfl
  have hBridge122 : q11EdgeS003G013082P07LogPositive.hi = N3.frac (533804086723) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (533804086720 : Int) * 17179869184 = (8340688855 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogK : Rat) * L2.lo))) = q11EdgeS003G013082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (533804086723 : Int) * 1099511627776 = (533804086723 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082P07LogY * q11EdgeS003G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P07LogY) * q11EdgeS003G013082P07LogP6) / ((1 : Rat) - (q11EdgeS003G013082P07LogY ^ 2))))) + ((q11EdgeS003G013082P07LogUp - q11EdgeS003G013082P07LogDown) / q11EdgeS003G013082P07LogDown)) + ((q11EdgeS003G013082P07LogK : Rat) * L2.hi))) = q11EdgeS003G013082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082P07LogValue : QI := ⟨((8340688855 : Rat) / 17179869184), ((533804086723 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P07LogValue_exact : logI q11EdgeS003G013082P07LogArgument = q11EdgeS003G013082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P07LogArgument q11EdgeS003G013082P07LogK q11EdgeS003G013082P07LogPositive q11EdgeS003G013082P07LogValue q11EdgeS003G013082P07LogK_exact q11EdgeS003G013082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P07LogArgument = N3.frac (40738852116964013630466088435206642805289) (25070459631322337204074629195744187890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25070459631322337204074629195744187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25070459631322337204074629195744187890624 rfl
  have hInt7 : (0 : Int) * 25070459631322337204074629195744187890625 < (40738852116964013630466088435206642805289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40738852116964013630466088435206642805288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P07LogPositive.lo = N3.frac (8340688855) (17179869184) := rfl
  have hBridge10 : q11EdgeS003G013082P07LogPositive.hi = N3.frac (533804086723) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082P07LogValue.lo = N3.frac (8340688855) (17179869184) := rfl
  have hBridge12 : q11EdgeS003G013082P07LogValue.hi = N3.frac (533804086723) (1099511627776) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8340688855 : Int) * 17179869184 = (8340688855 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS003G013082P07LogPositive.lo = q11EdgeS003G013082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (533804086723 : Int) * 1099511627776 = (533804086723 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082P07LogPositive.hi = q11EdgeS003G013082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P07AtanMagnitude : Rat := ((197557995270593042483 : Rat) / 41348405309375000000)
def q11EdgeS003G013082P07AtanReduced : Rat := ((41348405309375000000 : Rat) / 197557995270593042483)
def q11EdgeS003G013082P07AtanRatio : Rat := ((-32164374033093042483 : Rat) / 831580386391747169932)
def q11EdgeS003G013082P07AtanDown : Rat := ((-21263791107 : Rat) / 549755813888)
def q11EdgeS003G013082P07AtanUp : Rat := ((-42527582213 : Rat) / 1099511627776)
def q11EdgeS003G013082P07AtanIndex : Nat := 1
theorem q11EdgeS003G013082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P07AtanArgument = q11EdgeS003G013082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P07AtanArgument = N3.frac (197557995270593042483) (41348405309375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41348405309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41348405309374999999 rfl
  have hInt5 : (0 : Int) * 41348405309375000000 ≤ (197557995270593042483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197557995270593042483 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P07AtanMagnitude = N3.frac (197557995270593042483) (41348405309375000000) := rfl
  have hInt8 : (41348405309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41348405309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (197557995270593042483 : Int) * 41348405309375000000 = (197557995270593042483 : Int) * 41348405309375000000 := rfl
  have hBridge11 : q11EdgeS003G013082P07AtanArgument = q11EdgeS003G013082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P07AtanMagnitude = q11EdgeS003G013082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P07AtanMagnitude = N3.frac (197557995270593042483) (41348405309375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41348405309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41348405309374999999 rfl
  have hInt5 : (1 : Int) * 41348405309375000000 < (197557995270593042483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156209589961218042482 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (41348405309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 41348405309375000000 * (197557995270593042483 : Int) = (41348405309375000000 : Int) * 1 * (197557995270593042483 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P07AtanMagnitude) = N3.frac (41348405309375000000) (197557995270593042483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P07AtanReduced = N3.frac (41348405309375000000) (197557995270593042483) := rfl
  have hInt14 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (41348405309375000000 : Int) * 197557995270593042483 = (41348405309375000000 : Int) * 197557995270593042483 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P07AtanMagnitude) = q11EdgeS003G013082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P07AtanIndex_exact : atIdx q11EdgeS003G013082P07AtanReduced = q11EdgeS003G013082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P07AtanReduced = N3.frac (41348405309375000000) (197557995270593042483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (197557995270593042483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197557995270593042482 rfl
  have hInt12 : (1 : Int) * 197557995270593042483 ≤ (41348405309375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133229247204406957517 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (197557995270593042483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197557995270593042482 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (41348405309375000000 : Int) * 8 < (3 : Int) * 197557995270593042483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261886743336779127448 rfl
  have hBridge25 : q11EdgeS003G013082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P07AtanIndex]
theorem q11EdgeS003G013082P07AtanRatio_exact : (q11EdgeS003G013082P07AtanReduced - (q11EdgeS003G013082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P07AtanReduced * ((q11EdgeS003G013082P07AtanIndex : Rat) / 4)) = q11EdgeS003G013082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P07AtanReduced = N3.frac (41348405309375000000) (197557995270593042483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (790231981082372169932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((41348405309375000000 : Int) * 4 - (1 : Int) * 197557995270593042483) * (790231981082372169932 : Int) = (-32164374033093042483 : Int) * 197557995270593042483 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P07AtanReduced - ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-32164374033093042483) (790231981082372169932) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41348405309375000000 : Int) * (1 : Int) * (197557995270593042483 : Int) = (10337101327343750000 : Int) * 197557995270593042483 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P07AtanReduced * ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (10337101327343750000) (197557995270593042483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 197557995270593042483 + (10337101327343750000 : Int) * 1) * (197557995270593042483 : Int) = (207895096597936792483 : Int) * 1 * 197557995270593042483 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P07AtanReduced * ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (207895096597936792483) (197557995270593042483) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (790231981082372169932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (197557995270593042483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831580386391747169932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207895096597936792483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-32164374033093042483 : Int) * 197557995270593042483 * (831580386391747169932 : Int) = (-32164374033093042483 : Int) * 790231981082372169932 * (207895096597936792483 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P07AtanReduced - ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P07AtanReduced * ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-32164374033093042483) (831580386391747169932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P07AtanRatio = N3.frac (-32164374033093042483) (831580386391747169932) := rfl
  have hInt35 : (831580386391747169932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (831580386391747169932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-32164374033093042483 : Int) * 831580386391747169932 = (-32164374033093042483 : Int) * 831580386391747169932 := rfl
  have hBridge38 : ((q11EdgeS003G013082P07AtanReduced - ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P07AtanReduced * ((q11EdgeS003G013082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P07AtanDown_exact : rdn q11EdgeS003G013082P07AtanRatio = q11EdgeS003G013082P07AtanDown := by
  have hBridge1 : q11EdgeS003G013082P07AtanRatio = N3.frac (-32164374033093042483) (831580386391747169932) := rfl
  have hInt2 : 0 < (831580386391747169932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-42527582214 : Int) * 831580386391747169932 ≤ (-32164374033093042483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302677347841307981640 rfl
  have hInt4 : (-32164374033093042483 : Int) * 1099511627776 < ((-42527582214 : Int)+1) * 831580386391747169932 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528903038550439188291 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P07AtanRatio) = N3.frac (-42527582214) 1099511627776 := root129_rdn_cert (-42527582214 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42527582214 : Int) * 549755813888 = (-21263791107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P07AtanRatio) = q11EdgeS003G013082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P07AtanUp_exact : rup q11EdgeS003G013082P07AtanRatio = q11EdgeS003G013082P07AtanUp := by
  have hBridge1 : q11EdgeS003G013082P07AtanRatio = N3.frac (-32164374033093042483) (831580386391747169932) := rfl
  have hInt2 : 0 < (831580386391747169932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-42527582213 : Int)-1) * 831580386391747169932 < (-32164374033093042483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302677347841307981639 rfl
  have hInt4 : (-32164374033093042483 : Int) * 1099511627776 ≤ (-42527582213 : Int) * 831580386391747169932 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 528903038550439188292 rfl
  have hBridge5 : (rup q11EdgeS003G013082P07AtanRatio) = N3.frac (-42527582213) 1099511627776 := root129_rup_cert (-42527582213 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P07AtanUp = N3.frac (-42527582213) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42527582213 : Int) * 1099511627776 = (-42527582213 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P07AtanRatio) = q11EdgeS003G013082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P07AtanH0 : Rat := ((970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G013082P07AtanH1 : Rat := ((3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G013082P07AtanH2 : Rat := ((2123468958930680683967153617628724471306242600727855982197296044795307093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G013082P07AtanH3 : Rat := ((1003614659325003382686660651450072832123878740535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G013082P07AtanH4 : Rat := ((3320476664630051039872943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P07AtanP1 : Rat := ((452148812242132285449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082P07AtanP2 : Rat := ((204438548411970994483848516832756017131601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082P07AtanP3 : Rat := ((92436646840978344695197226558964249329729201141493147530373849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082P07AtanP4 : Rat := ((41795120076793808030508100762495543045437110226327168414662025177119338203752823201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082P07AtanP5 : Rat := ((18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082P07AtanP6 : Rat := ((8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082P07AtanH6_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 6 0 = q11EdgeS003G013082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P07AtanH5_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 5 1 = q11EdgeS003G013082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-452148812242132285449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH6)) = q11EdgeS003G013082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P07AtanDown ^ 2) 5 0 q11EdgeS003G013082P07AtanH6 q11EdgeS003G013082P07AtanH5 q11EdgeS003G013082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45d7fd8990f2c270 : q11EdgeS003G013082P07AtanH4 = N3.frac (3320476664630051039872943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanH4_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 4 2 = q11EdgeS003G013082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH4 = N3.frac (3320476664630051039872943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_45d7fd8990f2c270
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-452148812242132285449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-452148812242132285449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH5) = N3.frac (-452148812242132285449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-452148812242132285449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320476664630051039872943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH5)) = N3.frac (3320476664630051039872943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320476664630051039872943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320476664630051039872943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH5)) = q11EdgeS003G013082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P07AtanDown ^ 2) 4 1 q11EdgeS003G013082P07AtanH5 q11EdgeS003G013082P07AtanH4 q11EdgeS003G013082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_54a7e5639aaf2dc9 : q11EdgeS003G013082P07AtanH3 = N3.frac (1003614659325003382686660651450072832123878740535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanH3_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 3 3 = q11EdgeS003G013082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH3 = N3.frac (1003614659325003382686660651450072832123878740535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54a7e5639aaf2dc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P07AtanH4 = N3.frac (3320476664630051039872943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_45d7fd8990f2c270
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-452148812242132285449 : Int) * (3320476664630051039872943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-166816619998910511196095863195963412796411823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH4) = N3.frac (-166816619998910511196095863195963412796411823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-166816619998910511196095863195963412796411823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003614659325003382686660651450072832123878740535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH4)) = N3.frac (1003614659325003382686660651450072832123878740535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003614659325003382686660651450072832123878740535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003614659325003382686660651450072832123878740535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH4)) = q11EdgeS003G013082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P07AtanDown ^ 2) 3 2 q11EdgeS003G013082P07AtanH4 q11EdgeS003G013082P07AtanH3 q11EdgeS003G013082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3361ad0b16fdc638 : q11EdgeS003G013082P07AtanH2 = N3.frac (2123468958930680683967153617628724471306242600727855982197296044795307093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanH2_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 2 4 = q11EdgeS003G013082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH2 = N3.frac (2123468958930680683967153617628724471306242600727855982197296044795307093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3361ad0b16fdc638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P07AtanH3 = N3.frac (1003614659325003382686660651450072832123878740535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54a7e5639aaf2dc9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-452148812242132285449 : Int) * (1003614659325003382686660651450072832123878740535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-453783176162592512550237590519873609739792540124615358552283226975215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH3) = N3.frac (-453783176162592512550237590519873609739792540124615358552283226975215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-453783176162592512550237590519873609739792540124615358552283226975215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123468958930680683967153617628724471306242600727855982197296044795307093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH3)) = N3.frac (2123468958930680683967153617628724471306242600727855982197296044795307093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123468958930680683967153617628724471306242600727855982197296044795307093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123468958930680683967153617628724471306242600727855982197296044795307093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH3)) = q11EdgeS003G013082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P07AtanDown ^ 2) 2 3 q11EdgeS003G013082P07AtanH3 q11EdgeS003G013082P07AtanH2 q11EdgeS003G013082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edef724a84cc0aff : q11EdgeS003G013082P07AtanH1 = N3.frac (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanH1_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 1 5 = q11EdgeS003G013082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH1 = N3.frac (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edef724a84cc0aff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P07AtanH2 = N3.frac (2123468958930680683967153617628724471306242600727855982197296044795307093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3361ad0b16fdc638
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-452148812242132285449 : Int) * (2123468958930680683967153617628724471306242600727855982197296044795307093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-960123967613544453712990388406535424260156992290985160952681916113654833429459503817890389757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH2) = N3.frac (-960123967613544453712990388406535424260156992290985160952681916113654833429459503817890389757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-960123967613544453712990388406535424260156992290985160952681916113654833429459503817890389757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH2)) = N3.frac (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH2)) = q11EdgeS003G013082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P07AtanDown ^ 2) 1 4 q11EdgeS003G013082P07AtanH2 q11EdgeS003G013082P07AtanH1 q11EdgeS003G013082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e8d11eddb80ca1cc : q11EdgeS003G013082P07AtanH0 = N3.frac (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanH0_exact : hsum (-q11EdgeS003G013082P07AtanDown ^ 2) 0 6 = q11EdgeS003G013082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge8 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (-452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P07AtanH0 = N3.frac (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e8d11eddb80ca1cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P07AtanH1 = N3.frac (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edef724a84cc0aff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-452148812242132285449 : Int) * (3209443881337590545240749141628833378578943127098561874320309997265544169974503073671516654887689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-483715412968190172660538978737204458885963265188038499204595714548550936034522261822502962343947373972497177994645787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH1) = N3.frac (-483715412968190172660538978737204458885963265188038499204595714548550936034522261822502962343947373972497177994645787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-483715412968190172660538978737204458885963265188038499204595714548550936034522261822502962343947373972497177994645787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH1)) = N3.frac (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P07AtanDown ^ 2)) * q11EdgeS003G013082P07AtanH1)) = q11EdgeS003G013082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P07AtanDown ^ 2) 0 5 q11EdgeS003G013082P07AtanH1 q11EdgeS003G013082P07AtanH0 q11EdgeS003G013082P07AtanH1_exact hBridge33
theorem q11EdgeS003G013082P07AtanP0_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e55b3fb451508f43 : q11EdgeS003G013082P07AtanP1 = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanP1_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP1 = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e55b3fb451508f43
  have hBridge2 : q11EdgeS003G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge10 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (452148812242132285449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07AtanP0 * (q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452148812242132285449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (452148812242132285449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P07AtanP0 * (q11EdgeS003G013082P07AtanDown ^ 2)) = q11EdgeS003G013082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07AtanDown ^ 2) 0 q11EdgeS003G013082P07AtanP0 q11EdgeS003G013082P07AtanP1 q11EdgeS003G013082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62eb328a49b11800 : q11EdgeS003G013082P07AtanP2 = N3.frac (204438548411970994483848516832756017131601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanP2_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP2 = N3.frac (204438548411970994483848516832756017131601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62eb328a49b11800
  have hBridge2 : q11EdgeS003G013082P07AtanP1 = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e55b3fb451508f43
  have hBridge3 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge10 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452148812242132285449 : Int) * (452148812242132285449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (204438548411970994483848516832756017131601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07AtanP1 * (q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (204438548411970994483848516832756017131601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204438548411970994483848516832756017131601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (204438548411970994483848516832756017131601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P07AtanP1 * (q11EdgeS003G013082P07AtanDown ^ 2)) = q11EdgeS003G013082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07AtanDown ^ 2) 1 q11EdgeS003G013082P07AtanP1 q11EdgeS003G013082P07AtanP2 q11EdgeS003G013082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_74da8e6f959b5021 : q11EdgeS003G013082P07AtanP3 = N3.frac (92436646840978344695197226558964249329729201141493147530373849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanP3_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP3 = N3.frac (92436646840978344695197226558964249329729201141493147530373849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_74da8e6f959b5021
  have hBridge2 : q11EdgeS003G013082P07AtanP2 = N3.frac (204438548411970994483848516832756017131601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62eb328a49b11800
  have hBridge3 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge10 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204438548411970994483848516832756017131601 : Int) * (452148812242132285449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (92436646840978344695197226558964249329729201141493147530373849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07AtanP2 * (q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (92436646840978344695197226558964249329729201141493147530373849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92436646840978344695197226558964249329729201141493147530373849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (92436646840978344695197226558964249329729201141493147530373849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P07AtanP2 * (q11EdgeS003G013082P07AtanDown ^ 2)) = q11EdgeS003G013082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07AtanDown ^ 2) 2 q11EdgeS003G013082P07AtanP2 q11EdgeS003G013082P07AtanP3 q11EdgeS003G013082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1335bbeceec5fa4 : q11EdgeS003G013082P07AtanP4 = N3.frac (41795120076793808030508100762495543045437110226327168414662025177119338203752823201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanP4_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP4 = N3.frac (41795120076793808030508100762495543045437110226327168414662025177119338203752823201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c1335bbeceec5fa4
  have hBridge2 : q11EdgeS003G013082P07AtanP3 = N3.frac (92436646840978344695197226558964249329729201141493147530373849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_74da8e6f959b5021
  have hBridge3 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge10 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92436646840978344695197226558964249329729201141493147530373849 : Int) * (452148812242132285449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (41795120076793808030508100762495543045437110226327168414662025177119338203752823201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07AtanP3 * (q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (41795120076793808030508100762495543045437110226327168414662025177119338203752823201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41795120076793808030508100762495543045437110226327168414662025177119338203752823201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (41795120076793808030508100762495543045437110226327168414662025177119338203752823201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P07AtanP3 * (q11EdgeS003G013082P07AtanDown ^ 2)) = q11EdgeS003G013082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07AtanDown ^ 2) 3 q11EdgeS003G013082P07AtanP3 q11EdgeS003G013082P07AtanP4 q11EdgeS003G013082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_efeeb8256b48dce9 : q11EdgeS003G013082P07AtanP5 = N3.frac (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanP5_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP5 = N3.frac (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_efeeb8256b48dce9
  have hBridge2 : q11EdgeS003G013082P07AtanP4 = N3.frac (41795120076793808030508100762495543045437110226327168414662025177119338203752823201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c1335bbeceec5fa4
  have hBridge3 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge10 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41795120076793808030508100762495543045437110226327168414662025177119338203752823201 : Int) * (452148812242132285449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07AtanP4 * (q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P07AtanP4 * (q11EdgeS003G013082P07AtanDown ^ 2)) = q11EdgeS003G013082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07AtanDown ^ 2) 4 q11EdgeS003G013082P07AtanP4 q11EdgeS003G013082P07AtanP5 q11EdgeS003G013082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0c935eb10857030 : q11EdgeS003G013082P07AtanP6 = N3.frac (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanP6_exact : (q11EdgeS003G013082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P07AtanP6 = N3.frac (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0c935eb10857030
  have hBridge2 : q11EdgeS003G013082P07AtanP5 = N3.frac (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_efeeb8256b48dce9
  have hBridge3 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21263791107 : Int) * (-21263791107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (452148812242132285449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P07AtanDown ^ 2) = (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanDown) := pow_two q11EdgeS003G013082P07AtanDown
  have hBridge10 : (q11EdgeS003G013082P07AtanDown ^ 2) = N3.frac (452148812242132285449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18897613900239617014759766642897349897620676791814925472312085002791440628099737333467236722344161902249 : Int) * (452148812242132285449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P07AtanP5 * (q11EdgeS003G013082P07AtanDown ^ 2)) = N3.frac (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P07AtanP5 * (q11EdgeS003G013082P07AtanDown ^ 2)) = q11EdgeS003G013082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P07AtanDown ^ 2) 5 q11EdgeS003G013082P07AtanP5 q11EdgeS003G013082P07AtanP6 q11EdgeS003G013082P07AtanP5_exact hBridge19
def q11EdgeS003G013082P07AtanSeries : QI := ⟨((-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239 : Rat) / (385 * 2 ^ 507)), ((-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS003G013082P07AtanShifted : QI := ⟨((3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041 : Rat) / (36716461181640625 * 2 ^ 507)), ((3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G013082P07AtanPositive : QI := ⟨((20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993 : Rat) / (36716461181640625 * 2 ^ 507)), ((20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G013082P07AtanValue : QI := ⟨((187532291395 : Rat) / 137438953472), ((750129165581 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_51b0a528808edac4 : q11EdgeS003G013082P07AtanSeries.lo = N3.frac (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfa741e27c1dc549 : q11EdgeS003G013082P07AtanSeries.hi = N3.frac (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanSeries_exact : atser q11EdgeS003G013082P07AtanRatio = q11EdgeS003G013082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P07AtanRatio q11EdgeS003G013082P07AtanDown q11EdgeS003G013082P07AtanUp q11EdgeS003G013082P07AtanH0 q11EdgeS003G013082P07AtanP6 q11EdgeS003G013082P07AtanSeries
    q11EdgeS003G013082P07AtanDown_exact q11EdgeS003G013082P07AtanUp_exact q11EdgeS003G013082P07AtanH0_exact q11EdgeS003G013082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P07AtanDown = N3.frac (-21263791107) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082P07AtanUp = N3.frac (-42527582213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P07AtanH0 = N3.frac (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e8d11eddb80ca1cc
  have hBridge7 : q11EdgeS003G013082P07AtanP6 = N3.frac (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0c935eb10857030
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21263791107 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21263791106 rfl
  have hBridge11 : q11EdgeS003G013082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-21263791107 : Int) * (970381717266191777617895009088801439698278812359080567399041353766066033513656747203425017558020374015502816503165300453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-20633994130000237072667917538322140226745057773447539059756249658536115881802458304234736008291552485515662669693459153123484471471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanH0) = N3.frac (-20633994130000237072667917538322140226745057773447539059756249658536115881802458304234736008291552485515662669693459153123484471471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P07AtanDown) = N3.frac (21263791107) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21263791107) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21263791107 : Int) * (8544533679203751791756424109499514057096160211871410515054749208495697475672079116816240375399697722181437244322025703074801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (181689179261314728190585566889696161228102821757038534737567465837726100830958304772357586247598433995409801916293276389267376059594707 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) = N3.frac (181689179261314728190585566889696161228102821757038534737567465837726100830958304772357586247598433995409801916293276389267376059594707) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (181689179261314728190585566889696161228102821757038534737567465837726100830958304772357586247598433995409801916293276389267376059594707 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13976090712408825245429658991515089325238678596695271902889805064440469294689100367104429711353725691954600147407175106866721235353439 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) / (13 : Rat)) = N3.frac (13976090712408825245429658991515089325238678596695271902889805064440469294689100367104429711353725691954600147407175106866721235353439) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-20633994130000237072667917538322140226745057773447539059756249658536115881802458304234736008291552485515662669693459153123484471471 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (13976090712408825245429658991515089325238678596695271902889805064440469294689100367104429711353725691954600147407175106866721235353439 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanH0) - (((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) / (13 : Rat))) = N3.frac (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-20633994130000237072667917538322140226745057773447539059756249658536115881802458304234736008291552485515662669693459153123484471471 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (13976090712408825245429658991515089325238678596695271902889805064440469294689100367104429711353725691954600147407175106866721235353439 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-6236242066383495958690042699614018482349082388763202078780251750689083803765727153722233357725102651082062341385897024692651219930071534198106590658802209 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanH0) + (((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) / (13 : Rat))) = N3.frac (-6236242066383495958690042699614018482349082388763202078780251750689083803765727153722233357725102651082062341385897024692651219930071534198106590658802209) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-42527582213 : Int) * 549755813888 - (-21263791107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G013082P07AtanUp - q11EdgeS003G013082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-6236242066383495958690042699614018482349082388763202078780251750689083803765727153722233357725102651082062341385897024692651219930071534198106590658802209 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanH0) + (((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P07AtanUp - q11EdgeS003G013082P07AtanDown)) = N3.frac (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P07AtanSeries.lo = N3.frac (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51b0a528808edac4
  have hBridge53 : q11EdgeS003G013082P07AtanSeries.hi = N3.frac (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfa741e27c1dc549
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanH0) - (((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) / (13 : Rat))) = q11EdgeS003G013082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P07AtanDown * q11EdgeS003G013082P07AtanH0) + (((-q11EdgeS003G013082P07AtanDown) * q11EdgeS003G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P07AtanUp - q11EdgeS003G013082P07AtanDown)) = q11EdgeS003G013082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b7952ffd9ff34910 : q11EdgeS003G013082P07AtanShifted.lo = N3.frac (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82784b0f7612860b : q11EdgeS003G013082P07AtanShifted.hi = N3.frac (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanShifted_exact : atanS q11EdgeS003G013082P07AtanReduced = q11EdgeS003G013082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P07AtanReduced q11EdgeS003G013082P07AtanRatio q11EdgeS003G013082P07AtanIndex q11EdgeS003G013082P07AtanSeries q11EdgeS003G013082P07AtanShifted
    q11EdgeS003G013082P07AtanIndex_exact q11EdgeS003G013082P07AtanRatio_exact q11EdgeS003G013082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P07AtanSeries.lo = N3.frac (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51b0a528808edac4
  have hBridge9 : q11EdgeS003G013082P07AtanSeries.hi = N3.frac (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfa741e27c1dc549
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-6236242066383495969451632548168813921329919812229820859214034270144443168990877053341394714635709933752473219128265807497693333433596366485481941880950239 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P07AtanSeries.lo) = N3.frac (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-6236242066236782922572897068622573788321937732059929338921119195381371959349739834453970447111538460447364537565519416235407378399950993348921289164304929 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P07AtanSeries.hi) = N3.frac (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P07AtanShifted.lo = N3.frac (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7952ffd9ff34910
  have hBridge21 : q11EdgeS003G013082P07AtanShifted.hi = N3.frac (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82784b0f7612860b
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P07AtanSeries.lo) = q11EdgeS003G013082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P07AtanSeries.hi) = q11EdgeS003G013082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1dec6846a2ba8a17 : q11EdgeS003G013082P07AtanPositive.lo = N3.frac (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26b78da48d6ecf1b : q11EdgeS003G013082P07AtanPositive.hi = N3.frac (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P07AtanPositive_exact : atanP q11EdgeS003G013082P07AtanMagnitude = q11EdgeS003G013082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P07AtanMagnitude q11EdgeS003G013082P07AtanReduced q11EdgeS003G013082P07AtanShifted q11EdgeS003G013082P07AtanPositive
    q11EdgeS003G013082P07AtanReduced_exact q11EdgeS003G013082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P07AtanMagnitude = N3.frac (197557995270593042483) (41348405309375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41348405309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41348405309374999999 rfl
  have hInt7 : (1 : Int) * 41348405309375000000 < (197557995270593042483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156209589961218042482 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P07AtanShifted.lo = N3.frac (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7952ffd9ff34910
  have hBridge24 : q11EdgeS003G013082P07AtanShifted.hi = N3.frac (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82784b0f7612860b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (3174011694800789634447184717234477573774807332971028050132699331403145825899482302155469460786556912163352703612810800322208331139506750141241897994780632823574446166447 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P07AtanShifted.hi) = N3.frac (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (3174011694786797987947421146652995270563930671986109485075384714740064115532984269001269935478156167016181322438495585689117611285031948721485093955606765184096138473041 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P07AtanShifted.lo) = N3.frac (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P07AtanPositive.lo = N3.frac (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dec6846a2ba8a17
  have hBridge46 : q11EdgeS003G013082P07AtanPositive.hi = N3.frac (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26b78da48d6ecf1b
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P07AtanShifted.hi) = q11EdgeS003G013082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P07AtanShifted.lo) = q11EdgeS003G013082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P07AtanValue_exact : atanI q11EdgeS003G013082P07AtanArgument = q11EdgeS003G013082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P07AtanArgument q11EdgeS003G013082P07AtanMagnitude q11EdgeS003G013082P07AtanPositive q11EdgeS003G013082P07AtanValue
    q11EdgeS003G013082P07AtanMagnitude_exact q11EdgeS003G013082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P07AtanArgument = N3.frac (197557995270593042483) (41348405309375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41348405309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41348405309374999999 rfl
  have hInt7 : (0 : Int) * 41348405309375000000 ≤ (197557995270593042483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197557995270593042483 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P07AtanPositive.lo = N3.frac (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dec6846a2ba8a17
  have hBridge10 : q11EdgeS003G013082P07AtanPositive.hi = N3.frac (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26b78da48d6ecf1b
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1500258331160 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1462236734887070659334113412105086603334035748567012452223152396025616033005129349741437486188388182326081022178713324777513136664550944158737996978028649248127417581568 rfl
  have hInt13 : (20991082642034497794160429786664884798655907658861661083614402622006285466443998154709478985581681593911655670199719554923506912687837934069227949572384064174419134950993 : Int) * 1099511627776 < ((1500258331160 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13921740121070139056914397736315636951395055898485965379210773101008215895898675626211430989708500251549546094387578512851254487482981725830659990349971350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P07AtanPositive.lo) = N3.frac (1500258331160) 1099511627776 := root129_rdn_cert (1500258331160 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1500258331162 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1462237981725584405086187998589969800783231391243626421137174272293999891343552075373903276539172518413058066285104024564980430145520621489359939985305489213279923339263 rfl
  have hInt17 : (20991082642048489440737113241526153150448026875588683266445362696904632065967665815348847670534601363938591393753519211725975768125144194677128591732295595163844432581039 : Int) * 1099511627776 ≤ (1500258331162 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13921738874231625311162323149830753753945860255809351410296751224739832037560252900578965199357715915462569050281187813063787194002012048500038047342694510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS003G013082P07AtanPositive.hi) = N3.frac (1500258331162) 1099511627776 := root129_rup_cert (1500258331162 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P07AtanValue.lo = N3.frac (187532291395) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G013082P07AtanValue.hi = N3.frac (750129165581) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1500258331160 : Int) * 137438953472 = (187532291395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P07AtanPositive.lo) = q11EdgeS003G013082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1500258331162 : Int) * 549755813888 = (750129165581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P07AtanPositive.hi) = q11EdgeS003G013082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P07 : EV := ⟨⟨((-323536788609 : Rat) / 549755813888), ((-647073577215 : Rat) / 1099511627776)⟩, ⟨((8340688855 : Rat) / 34359738368), ((533804086723 : Rat) / 2199023255552)⟩, ⟨((187532291395 : Rat) / 137438953472), ((750129165581 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G013082P07AtU_exact : edge q11EdgeS003G013082P07U q11EdgeS003G013082Y = q11EdgeS003G013082P07 := by
  refine q11Edge082_exact q11EdgeS003G013082P07U q11EdgeS003G013082Y q11EdgeS003G013082P07LogArgument q11EdgeS003G013082P07AtanArgument q11EdgeS003G013082P07LogValue q11EdgeS003G013082P07AtanValue q11EdgeS003G013082P07
    q11EdgeS003G013082P07LogArgument_exact q11EdgeS003G013082P07AtanArgument_exact q11EdgeS003G013082P07LogValue_exact q11EdgeS003G013082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P07U = N3.frac (197557995270593042483) (158336539154177350625) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (158336539154177350625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158336539154177350624 rfl
  have hInt18 : (0 : Int) * 158336539154177350625 ≤ (197557995270593042483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197557995270593042483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P07LogValue.lo = N3.frac (8340688855) (17179869184) := rfl
  have hBridge25 : q11EdgeS003G013082P07LogValue.hi = N3.frac (533804086723) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (8340688855 : Int) * (34359738368 : Int) = (8340688855 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) = N3.frac (8340688855) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (533804086723 : Int) * (2199023255552 : Int) = (533804086723 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) = N3.frac (533804086723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P07AtanValue.lo = N3.frac (187532291395) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G013082P07AtanValue.hi = N3.frac (750129165581) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((8340688855 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-26019049513 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) - (1 : Rat)) = N3.frac (-26019049513) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5440402059432121781746401280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (197557995270593042483 : Int) * (-26019049513 : Int) * (5440402059432121781746401280000 : Int) = (-5140271260634580205238489460779 : Int) * 158336539154177350625 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5140271260634580205238489460779) (5440402059432121781746401280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (544040205943212178174640128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (187532291395 : Int) * (544040205943212178174640128 : Int) = (193854029829906940633203125 : Int) * 253338462646683761 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.lo) = N3.frac (193854029829906940633203125) (544040205943212178174640128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5440402059432121781746401280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (544040205943212178174640128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5440402059432121781746401280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5140271260634580205238489460779 : Int) * 544040205943212178174640128 + (193854029829906940633203125 : Int) * 5440402059432121781746401280000) * (5440402059432121781746401280000 : Int) = (-3201730962335510798906458210779 : Int) * 5440402059432121781746401280000 * 544040205943212178174640128 := rfl
  have hBridge57 : ((q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.lo)) = N3.frac (-3201730962335510798906458210779) (5440402059432121781746401280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((533804086723 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1665219168829 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1665219168829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (158336539154177350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (348185731803655794031769681920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (197557995270593042483 : Int) * (-1665219168829 : Int) * (348185731803655794031769681920000 : Int) = (-328977360680020459149451546362407 : Int) * 158336539154177350625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) - (1 : Rat))) = N3.frac (-328977360680020459149451546362407) (348185731803655794031769681920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (750129165581 : Int) * (2176160823772848712698560512 : Int) = (775416119320661472665546875 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.hi) = N3.frac (775416119320661472665546875) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (348185731803655794031769681920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (348185731803655794031769681920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-328977360680020459149451546362407 : Int) * 2176160823772848712698560512 + (775416119320661472665546875 : Int) * 348185731803655794031769681920000) * (348185731803655794031769681920000 : Int) = (-204910781588714623522964046362407 : Int) * 348185731803655794031769681920000 * 2176160823772848712698560512 := rfl
  have hBridge77 : ((q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.hi)) = N3.frac (-204910781588714623522964046362407) (348185731803655794031769681920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5440402059432121781746401280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-647073577218 : Int) * 5440402059432121781746401280000 ≤ (-3201730962335510798906458210779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2580853816393663455155240042496 rfl
  have hInt80 : (-3201730962335510798906458210779 : Int) * 1099511627776 < ((-647073577218 : Int)+1) * 5440402059432121781746401280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2859548243038458326591161237503 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.lo))) = N3.frac (-647073577218) 1099511627776 := root129_rdn_cert (-647073577218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (348185731803655794031769681920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-647073577215 : Int)-1) * 348185731803655794031769681920000 < (-204910781588714623522964046362407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302307329232892898735226951303167 rfl
  have hInt84 : (-204910781588714623522964046362407 : Int) * 1099511627776 ≤ (-647073577215 : Int) * 348185731803655794031769681920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45878402570762895296542730616832 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.hi))) = N3.frac (-647073577215) 1099511627776 := root129_rup_cert (-647073577215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P07.g.lo = N3.frac (-323536788609) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-647073577218 : Int) * 549755813888 = (-323536788609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.lo))) = q11EdgeS003G013082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P07.g.hi = N3.frac (-647073577215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-647073577215 : Int) * 1099511627776 = (-647073577215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P07AtanValue.hi))) = q11EdgeS003G013082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P07.l.lo = N3.frac (8340688855) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8340688855 : Int) * 34359738368 = (8340688855 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.lo) = q11EdgeS003G013082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P07.l.hi = N3.frac (533804086723) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (533804086723 : Int) * 2199023255552 = (533804086723 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P07LogValue.hi) = q11EdgeS003G013082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P07.a.lo = N3.frac (187532291395) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (187532291395 : Int) * 137438953472 = (187532291395 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G013082P07AtanValue.lo = q11EdgeS003G013082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P07.a.hi = N3.frac (750129165581) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (750129165581 : Int) * 549755813888 = (750129165581 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G013082P07AtanValue.hi = q11EdgeS003G013082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P07_exact : edge (q11EdgeS003G013082X - pinnedEdge 7) q11EdgeS003G013082Y = q11EdgeS003G013082P07 := by
  rw [q11EdgeS003G013082P07U_exact]
  exact q11EdgeS003G013082P07AtU_exact

end Li2Lean.P0.Q11Data
end
